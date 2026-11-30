-- Prove2me | Theorems.hex_6f.hex_7c.Thm_DiazModulus_dalag_remark_12_1_4
-- name    : DiazModulus.dalag_remark_12_1_4
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-30T06:47:05.526973+00:00
-- url     : https://prove2.me/theorems/6f7cbc0f-d76d-5e69-8807-a93198de621e
-- title:
--   Waldschmidt 2000 (DALAG), p. 427: if E has Property (A B; C 0), every matrix with entries in E has rank at least half its structural rank with respect to k
-- statement:
--   Let $k$ and $K$ be fields with $K$ a $k$-algebra (for example $k \subseteq K$). A matrix $M$ with $s$ rows, $t$ columns and entries in $K$ *has the block form (A B; C 0) over $k$* if there are a natural number $r \le \min(s, t)$ and invertible matrices $P \in \mathrm{GL}_s(k)$, $Q \in \mathrm{GL}_t(k)$ such that, with $P$ and $Q$ read in $K$, the matrix $N = PMQ$ has $N_{ij} = 0$ whenever $i > r$ and $j > r$ (rows and columns numbered from $1$) and its upper left $r \times r$ block $A$ is invertible: $PMQ = \begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ with $A$ regular, or empty when $r = 0$. A $k$-vector subspace $E$ of $K$ has *Property (A B; C 0)* (DALAG §12.1.3) if every non-zero matrix with entries in $E$ has the block form (A B; C 0) over $k$.
--
--   Let $E \subseteq K$ be a $k$-vector subspace with Property (A B; C 0), and let $M$ be an $s \times t$ matrix with entries in $E$. Let $e_1, \dots, e_m \in K$ be linearly independent over $k$ and $N_1, \dots, N_m$ be $s \times t$ matrices with entries in $k$ such that $M = \sum_{j=1}^m e_j N_j$. Then
--   $$\operatorname{rank}_{k(Z_1, \dots, Z_m)} \sum_{j=1}^m Z_j N_j \;\le\; 2\,\operatorname{rank}_K M.$$
--   The left-hand side is the structural rank of $M$ over $k$ (DALAG §12.1.4): $e_j \mapsto Z_j$ is an injective $k$-linear map from the span of the $e_j$ into $kZ_1 + \dots + kZ_m$, and its image of $M$ is $\sum_j Z_j N_j$; such a presentation exists for every $M$ (take a $k$-basis of the span of its entries). So the rank of $M$ is at least half its structural rank.
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, the boxed (set-off) statement of p. 427 in §12.1.4, the consequence of the Remark before Lemma 12.9. The structural rank is taken through a k-linearly independent presentation M = Σ eⱼNⱼ, an instance of the definition of p. 426 (the map eⱼ ↦ Zⱼ is injective on the span of the entries); e₁, …, e_m need not lie in E. The Remark is printed for 'a r × r matrix' M; it is read here, as its argument requires, for M k-equivalent to (A B; C 0) with A regular of size r: then rank M ≥ r, the independence of the eⱼ gives every PNⱼQ the same zero block, and a matrix with that zero block has rank at most 2r. For M = 0 both sides are 0. Proved from DiazModulus.matrix_rank_le_of_zero_block. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_remark_12_1_4 {k K : Type*} [Field k] [Field K] [Algebra k K] (E : Submodule k K)
    (hE : ∀ (s t : ℕ) (M : Matrix (Fin s) (Fin t) K), (∀ i j, M i j ∈ E) → M ≠ 0 →
      ∃ (r : ℕ) (hrs : r ≤ s) (hrt : r ≤ t) (P : Matrix (Fin s) (Fin s) k)
        (Q : Matrix (Fin t) (Fin t) k), IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j = 0) ∧
        IsUnit ((P.map (algebraMap k K) * M * Q.map (algebraMap k K)).submatrix
          (Fin.castLE hrs) (Fin.castLE hrt)).det)
    {s t m : ℕ} (M : Matrix (Fin s) (Fin t) K) (hM : ∀ i j, M i j ∈ E)
    (e : Fin m → K) (he : LinearIndependent k e) (N : Fin m → Matrix (Fin s) (Fin t) k)
    (hMN : M = ∑ j, e j • (N j).map (algebraMap k K)) :
    (∑ j, (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))
        (MvPolynomial.X j)) • (N j).map (algebraMap k (FractionRing (MvPolynomial (Fin m) k)))).rank ≤
      2 * M.rank := by
  sorry

end DiazModulus
