# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can polynomially many beam splitter repetitions yield a unitary two-design?

## Original statement

    Fix an integer $k\ge 1$. For each $n\ge 2$, let $U_{0,n}$ be a connected, time-ordered pattern of $J_n$ RBS or FBS gates on $n$ qubits, where $J_n=O(n^a)$ for some $a\ge 0$. In the weight-$k$ sector for $n>k$, write $d_{k,n}=\binom nk$. For a sequence of positive integers $(L_n)$, let $U_{n,L_n}(\theta)$ be the circuit obtained by repeating $U_{0,n}$ exactly $L_n$ times, with fresh independent uniform angles on $[0,2\pi]$ for every gate occurrence. Define the error by
    $$
    D_n(L_n)=\left\|\mathbb E_{V\sim \mu_{\mathrm{Haar}}(U(d_{k,n}))}\big[V^{\otimes 2}\otimes\overline V^{\otimes 2}\big]-\mathbb E_\theta\big[U_{n,L_n}(\theta)^{\otimes 2}\otimes\overline{U_{n,L_n}(\theta)}^{\otimes 2}\big]\right\|_{\mathrm{op}}.
    $$
    The bar denotes entrywise complex conjugation and the norm is the Euclidean operator norm.
    
    All growth conditions are as $n\to\infty$ with $k$ fixed. The exponential bound allows constants $C>0$, $\alpha>0$, and a threshold depending on the family and repetition sequence, with $D_n(L_n)\le C e^{-\alpha n}$ for all sufficiently large $n$.
    
    For every such family, does there exist a positive-integer repetition sequence with $L_n=O(n^b)$ for some $b\ge 0$ and $D_n(L_n)=O(e^{-\alpha n})$ for some $\alpha>0$?

## Source or original work

    Léo Monbroussou, Eliott Z. Mamon, Jonas Landman, Alex B. Grilo, Romain Kukla, Elham Kashefi. Trainability and Expressivity of Hamming-Weight Preserving Quantum Circuits for Machine Learning. Quantum 9, 1745 (2025). DOI 10.22331/q-2025-05-15-1745. Appendix F, subsection ten, page 46, the existence question about polynomially many repetitions preceding Equation F dot Ninety-three and its ensuing discussion, with the error defined in Equations F dot Ninety and F dot Ninety-one.

## Definitions and assumptions

    The computational basis of the sector consists of binary strings of length $n$ with exactly $k$ ones. Each gate acts on two distinct qubits. Connectivity means that the undirected graph of gate pairs on all $n$ qubits is connected. For each fixed configuration of the other qubits, the gate fixes $\lvert 00\rangle$ and $\lvert 11\rangle$. On $\lvert 01\rangle,\lvert 10\rangle$ its matrix is
    $$
    \begin{pmatrix}\cos\theta & \sigma\sin\theta\\-\sigma\sin\theta & \cos\theta\end{pmatrix},
    $$
    where $\sigma=1$ for RBS and $\sigma=(-1)^f$ for FBS, with $f$ the number of occupied qubits strictly between the two endpoints.
    
    The Lean target uses the projection onto the span of the two unitary-invariant pairings for the complex Haar moment. Its angle averages use eight equally spaced angles per gate, which exactly integrate all Fourier modes that occur in a single-gate second moment.
