-- Prove2me | Theorems.hex_da.hex_89.Thm_HarrowNielsenRobust_eq_73_74
-- name    : HarrowNielsenRobust.eq_73_74
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:55.524655+00:00
-- url     : https://prove2.me/theorems/da8931db-f6af-5de4-8b5c-dc2bed3cf16f
-- title:
--   Eqs. (73)–(74) — $R_g\le R_s$, $R(\rho(\mathcal E))\le R_s(\mathcal E)$, $R(\rho(U))\le R_g(U)$
-- statement:
--   For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$, $R_g(\mathcal E)\le R_s(\mathcal E)$ and $R(\rho(\mathcal E))\le R_s(\mathcal E)$ (Eq. (73)); for every unitary $U$, $R(\rho(U))\le R_g(U)$ (Eq. (74)); state robustness for the $R_AA:BR_B$ cut.
--
--   Differences from the source:
--   - encoding: ρ(E) on R_A A B R_B, cut R_A A : B R_B (Eq. (5)) → choi E indexed by ((r,x),(y,s)) ∈ (a×a)×(b×b); the cut is the outer product; reason: same operator, reordered tensor factors
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Eqs. (73)-(74), p. 11

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eqs. (73)–(74), arXiv:quant-ph/0301108v1, p. 11. For every trace-preserving quantum operation
`E`, `R_g(E) ≤ R_s(E)` and `R(ρ(E)) ≤ R_s(E)`; for every unitary `U`, `R(ρ(U)) ≤ R_g(U)`. -/
theorem eq_73_74 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] :
    (∀ E : MatrixMap (a × b) (a × b) ℂ, IsChannel E →
      globalRob E ≤ sepRob E ∧ robState (choi E) ≤ sepRob E) ∧
    ∀ U : Matrix (a × b) (a × b) ℂ, U ∈ Matrix.unitaryGroup (a × b) ℂ →
      robState (choi (adU U)) ≤ globalRob (adU U) := by sorry

end HarrowNielsenRobust
