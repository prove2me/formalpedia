-- Prove2me | Theorems.hex_63.hex_96.Thm_CommutativeRankNC_Approximation_Aux_lemma_5_1_math
-- name    : CommutativeRankNC.Approximation.Aux.lemma_5_1_math
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:57.162242+00:00
-- url     : https://prove2.me/theorems/639669ce-1175-5ace-9165-7cfd049ba21c
-- title:
--   Lemma 5.1 (mathematical part): universal bounded rational directions
-- statement:
--   This is the purely mathematical content of Lemma 5.1 (the universal family of bounded rational directions), separated from its parallel-enumeration clause.
--
--   Fix an integer $k\ge 1$. For every $m$, let $D_{k,m}\subseteq\mathbb Q^m$ be the explicit finite family obtained by dehomogenizing the subset sums
--   $$\tilde b=\sum_{j\in S}\epsilon^{(j)},\qquad S\subseteq[k],\ \epsilon^{(1)},\dots,\epsilon^{(k)}\in H_{m+1},$$
--   of $k$ vectors from the 4-wise independent sign family $H_{m+1}\subseteq\{\pm1\}^{m+1}$: $b=(\tilde b_1/\tilde b_0,\dots,\tilde b_m/\tilde b_0)$ if $\tilde b_0\neq0$ and $b=(\tilde b_1,\dots,\tilde b_m)$ otherwise. Let $\beta_k=(3/50)^k$. Then there are constants $C>0$ and $d$ such that for every $m$:
--
--   1. $|D_{k,m}|\le C\,(m+2)^d$;
--   2. every coordinate of every $b\in D_{k,m}$ has reduced numerator of absolute value at most $k$ and denominator at most $k$;
--   3. for every $n$, every tuple $B_1,\dots,B_m\in\mathbb Q^{n\times n}$ and every $A$ in the matrix space $\mathcal B=\langle B_1,\dots,B_m\rangle$, the matrix $A$ admits a rank normalization $LAR=\begin{pmatrix}I_r&0\\0&0\end{pmatrix}$, and for every such normalization some $b\in D_{k,m}$ satisfies
--   $$\operatorname{rank}J_k\bigl(A,B(b)\bigr)\ \ge\ \beta_k\,\operatorname{rank}_{\mathbb Q(x)}J_k\bigl(A,B(x)\bigr),$$
--   where $J_k$ is the block lower-triangular Toeplitz matrix of the first $k$ coefficients $h_0,\dots,h_{k-1}$ of the Schur complement $Z-tP(I_r+tX)^{-1}Q$ computed in the normalized coordinates.
--
--   **Formalization Note** The family is `directionFamily k m` of the mission definitions; ranks of the generic matrix are taken over the fraction field of $\mathbb Q[x_1,\dots,x_m]$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Lemma 5.1 p.21, proof §5.2 pp.24–27 (eqs. 18–22)

import Definitions.hex_ec.hex_be.Def_CommutativeRankNC_Approximation_Boosting

namespace CommutativeRankNC.Approximation

theorem Aux.lemma_5_1_math (k : ℕ) (hk : 0 < k) :
    ∃ C d : ℕ, 0 < C ∧ ∀ m : ℕ,
      (directionFamily k m).card ≤ C * (m+2)^d ∧
      (∀ b ∈ directionFamily k m, ∀ i, (b i).num.natAbs ≤ k ∧ (b i).den ≤ k) ∧
      ∀ (n : ℕ) (B : Fin m → QMatrix n) (A : QMatrix n), A ∈ matrixSpace B →
        Nonempty (Normalization A) ∧ ∀ S : Normalization A,
          ∃ b ∈ directionFamily k m,
            beta k * ((genericJ S B k).rank : ℝ) ≤
              ((scalarJ S (pencilEval B b) k).rank : ℝ) := by sorry

end CommutativeRankNC.Approximation
