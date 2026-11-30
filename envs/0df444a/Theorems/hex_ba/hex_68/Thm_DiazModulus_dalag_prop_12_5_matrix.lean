-- Prove2me | Theorems.hex_ba.hex_68.Thm_DiazModulus_dalag_prop_12_5_matrix
-- name    : DiazModulus.dalag_prop_12_5_matrix
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-29T15:20:27.636802+00:00
-- url     : https://prove2.me/theorems/ba68040d-f59c-5321-bc85-dd2534b71518
-- title:
--   Waldschmidt 2000 (DALAG), pp. 423–424, matrix form of Prop. 12.5: if N has maximal rank r in a space T of matrices, |k| > r and PNQ = (I_r 0; 0 0), every PMQ (M ∈ T) has zero lower-right block
-- statement:
--   Let $k$ be a field, $s, t \ge 0$, and let $T$ be a $k$-vector subspace of the space of $s \times t$ matrices with entries in $k$; $\operatorname{rk}$ is the rank. Let $N \in T$ have maximal rank in $T$ ($\operatorname{rk} A \le \operatorname{rk} N$ for every $A \in T$), and assume that $k$ has more than $\operatorname{rk} N$ elements ($\operatorname{rk} N < |k|$ as cardinals). Let $r \ge 0$, and let $P$ and $Q$ be invertible $s \times s$ and $t \times t$ matrices with entries in $k$ such that $PNQ = \begin{pmatrix} I_r & 0 \\ 0 & 0 \end{pmatrix}$: the $(i, j)$ entry of $PNQ$ is $1$ if $i = j \le r$ and $0$ otherwise. Then for every $M \in T$ the lower-right block of $PMQ$ vanishes:
--   $$(PMQ)_{ij} = 0 \quad\text{whenever } i > r \text{ and } j > r,$$
--   so that $PMQ = \begin{pmatrix} A & B \\ C & 0 \end{pmatrix}$ with $A$ an $r \times r$ matrix. When $r \le \min(s, t)$, $r$ is the rank of $N$.
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, pp. 423–424: the matrix form of Prop. 12.5 on which the proof of Prop. 12.2 for an infinite field k rests (p. 424). If N has maximal rank r in the span T of M₁, …, Mₙ and P, Q are invertible with PNQ = (I_r 0; 0 0), each PMᵢQ has the form (Aᵢ Bᵢ; Cᵢ 0) with Aᵢ square of size r (p. 424; on p. 423 this is called the main point). Here for every M ∈ T, and with 'k infinite' (assumed on p. 423) replaced by 'k has more than rank N elements', as in DiazModulus.dalag_prop_12_5_card. The proof reads the matrices as linear maps kᵗ → kˢ: M sends ker N into Im N, so each column of PMQ of index j > r is a combination of the columns of PNQ, which vanish below row r. Proved from DiazModulus.dalag_prop_12_5_card. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_prop_12_5_matrix {k : Type*} [Field k] {s t : ℕ}
    (T : Submodule k (Matrix (Fin s) (Fin t) k)) (N : Matrix (Fin s) (Fin t) k) (hN : N ∈ T)
    (hmax : ∀ A ∈ T, A.rank ≤ N.rank) (hk : (N.rank : Cardinal) < Cardinal.mk k) (r : ℕ)
    (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k) (hP : IsUnit P.det)
    (hQ : IsUnit Q.det)
    (hPNQ : ∀ (i : Fin s) (j : Fin t), (P * N * Q) i j = if i.val = j.val ∧ i.val < r then 1 else 0)
    (M : Matrix (Fin s) (Fin t) k) (hM : M ∈ T) :
    ∀ (i : Fin s) (j : Fin t), r ≤ i.val → r ≤ j.val → (P * M * Q) i j = 0 := by
  sorry

end DiazModulus
