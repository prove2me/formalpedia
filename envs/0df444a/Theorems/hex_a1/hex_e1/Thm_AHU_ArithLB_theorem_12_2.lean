-- Prove2me | Theorems.hex_a1.hex_e1.Thm_AHU_ArithLB_theorem_12_2
-- name    : AHU.ArithLB.theorem_12_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:42.89335+00:00
-- url     : https://prove2.me/theorems/a1e1e1e3-194e-5024-bfc9-89d79a5493d9
-- title:
--   Theorem 12.2 — column rank $q\ge1$ modulo $F^r$ forces $q$ active multiplications in every computation of $Mx+y$
-- statement:
--   Let $F$ be a field, $M$ an $r\times p$ matrix with entries in $F[a_1,\dots,a_n]$, $x=[x_1,\dots,x_p]^{\mathsf T}$, and $y$ a vector of dimension $r$ with entries in $F[a_1,\dots,a_n]$. If $M$ has column rank $q$ modulo $F^r$ and $q\ge1$, then every computation with respect to $F$ (inputs $a_1,\dots,a_n,x_1,\dots,x_p$) that computes the components of $Mx+y$ has at least $q$ active multiplications (active with respect to $x_1,\dots,x_p$).
--
--   Differences from the source:
--   - encoding: indeterminates $a_1,\dots,a_n,x_1,\dots,x_p$ → `Fin n ⊕ Fin p`, 0-based, all available as inputs; reason: a computation that uses only some inputs is one of these; same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 12.2, p. 436

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst
import Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec
import Definitions.hex_f2.hex_bc.Def_AHU_ArithLB_ActiveMulCount

open MvPolynomial

namespace AHU.ArithLB

/-- **Theorem 12.2** (Aho–Hopcroft–Ullman 1974, p. 436). Let `M` be an `r × p` matrix with
elements from `F[a_1, …, a_n]` and `y` a vector of dimension `r` with elements from
`F[a_1, …, a_n]`. If `M` has column rank `q ≥ 1` modulo `F^r`, then any computation of `Mx + y`
has at least `q` active multiplications (with respect to the indeterminates `x_1, …, x_p`). -/
theorem theorem_12_2 {F : Type*} [Field F] {n p r q : ℕ}
    (M : Matrix (Fin r) (Fin p) (MvPolynomial (Fin n) F))
    (y : Fin r → MvPolynomial (Fin n) F)
    (hq : colRankModConst M = q) (hq1 : 1 ≤ q)
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVecAdd M y)) :
    q ≤ P.activeMulCount (Set.range Sum.inr) := by sorry
