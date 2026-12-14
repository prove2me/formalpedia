-- Prove2me | Theorems.hex_d6.hex_db.Thm_AHU_ArithLB_theorem_12_1
-- name    : AHU.ArithLB.theorem_12_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:57:13.455009+00:00
-- url     : https://prove2.me/theorems/d6db97c9-8536-5d83-8475-215ebc9c23d0
-- title:
--   Theorem 12.1 — row rank $r$ modulo $F^p$ forces $r$ multiplication steps in every computation of $Mx$
-- statement:
--   Let $F$ be a field, $M$ a matrix with $m$ rows and $p$ columns and entries in $F[a_1,\dots,a_n]$, and $x=[x_1,\dots,x_p]^{\mathsf T}$. If the row rank of $M$ modulo $F^p$ is $r$, then every computation with respect to $F$ (inputs $a_1,\dots,a_n,x_1,\dots,x_p$) that computes the components of $Mx$ has at least $r$ multiplication steps.
--
--   Differences from the source:
--   - generalization: $M$ is an $r\times p$ matrix of row rank $r$ (convention 3, p. 433) → $M$ has any number $m$ of rows and row rank $r$; reason: the proof's first sentence reduces to this ("assume without loss of generality that $M$ has $r$ rows"); $m=r$ is the source's case.
--   - encoding: indeterminates $a_1,\dots,a_n,x_1,\dots,x_p$ → `Fin n ⊕ Fin p`, 0-based, all of them available as inputs; reason: a computation that uses only some inputs is one of these; same instances.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 12.1, p. 433

import Mathlib
import Definitions.hex_4a.hex_49.Def_AHU_ArithLB_Computation
import Definitions.hex_3d.hex_98.Def_AHU_ArithLB_LinIndepModConst
import Definitions.hex_a3.hex_42.Def_AHU_ArithLB_MatVec

open MvPolynomial

namespace AHU.ArithLB

/-- **Theorem 12.1** (Aho–Hopcroft–Ullman 1974, p. 433). Let `M` be a matrix with elements from
`F[a_1, …, a_n]` and `x = [x_1, …, x_p]ᵀ`. If the row rank of `M` modulo `F^p` is `r`, then any
computation of `Mx` requires at least `r` multiplication steps.

`M` has `m` rows (the proof reduces to `m = r`); the computation has inputs
`a_1, …, a_n, x_1, …, x_p` (`Fin n ⊕ Fin p`) and every `*` step is counted. -/
theorem theorem_12_1 {F : Type*} [Field F] {n p m r : ℕ}
    (M : Matrix (Fin m) (Fin p) (MvPolynomial (Fin n) F))
    (hr : rowRankModConst M = r)
    (P : Computation (Fin n ⊕ Fin p) F) (hP : P.Computes (matVec M)) :
    r ≤ P.mulCount := by sorry
