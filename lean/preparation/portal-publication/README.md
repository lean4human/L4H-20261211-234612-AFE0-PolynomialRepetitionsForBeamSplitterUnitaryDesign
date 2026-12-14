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

## Source attribution

Authors: Léo Monbroussou, Eliott Z. Mamon, Jonas Landman, Alex B. Grilo, Romain Kukla, Elham Kashefi

Location: Appendix F, subsection ten, page 46, the existence question about polynomially many repetitions preceding Equation F dot Ninety-three and its ensuing discussion, with the error defined in Equations F dot Ninety and F dot Ninety-one.

Monbroussou, Mamon, Landman, Grilo, Kukla and Kashefi raised the polynomial repetition question and credited Larocca and coauthors for the criterion they use to express it.

Previous manuscript commit: `535b12ab18ba305337e1668d6f7c83ed1f658cbe`

## 中文题名

多项式次数的分束器重复能否得到近似酉二设计？

## 中文题面

固定整数 $k\ge 1$。对每个 $n\ge 2$，设 $U_{0,n}$ 是 $n$ 个量子比特上的一个连通 RBS 或 FBS 门模式，含按时间排序的 $J_n$ 个门，并且 $J_n=O(n^a)$ 对某个 $a\ge 0$ 成立。在 $n>k$ 时，记重量 $k$ 扇区的维数为 $d_{k,n}=\binom nk$。对正整数序列 $(L_n)$，令 $U_{n,L_n}(\theta)$ 为将 $U_{0,n}$ 重复恰好 $L_n$ 次得到的电路。每次使用每个门时，其角度均在 $[0,2\pi]$ 上独立均匀抽取。定义误差
$$
D_n(L_n)=\left\|\mathbb E_{V\sim \mu_{\mathrm{Haar}}(U(d_{k,n}))}\big[V^{\otimes 2}\otimes\overline V^{\otimes 2}\big]-\mathbb E_\theta\big[U_{n,L_n}(\theta)^{\otimes 2}\otimes\overline{U_{n,L_n}(\theta)}^{\otimes 2}\big]\right\|_{\mathrm{op}}.
$$
上划线表示逐项复共轭，范数为欧氏算子范数。

所有增长条件均取固定 $k$、$n\to\infty$。指数界允许常数 $C>0$、$\alpha>0$ 以及起始阈值依赖于门模式族与重复次数序列，并要求所有充分大的 $n$ 满足 $D_n(L_n)\le C e^{-\alpha n}$。

对每个这样的门模式族，是否都存在正整数重复次数序列及 $b\ge 0$、$\alpha>0$，使得 $L_n=O(n^b)$ 且 $D_n(L_n)=O(e^{-\alpha n})$？
