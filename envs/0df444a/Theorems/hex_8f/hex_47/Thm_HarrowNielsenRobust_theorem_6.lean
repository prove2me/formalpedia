-- Prove2me | Theorems.hex_8f.hex_47.Thm_HarrowNielsenRobust_theorem_6
-- name    : HarrowNielsenRobust.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:07.029528+00:00
-- url     : https://prove2.me/theorems/8f474638-a64b-5429-ba24-a14f57ee26d8
-- title:
--   Theorem 6 (corrected: $\max_UR_r(U)=d_A^2d_B^2/2$ needs $d_A,d_B\ge2$ and one of them even) — depolarizing noise is the worst noise
-- statement:
--   (i) For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$, $\sup_UR(U\|\mathcal E)\ge\sup_UR_r(U)$, the suprema over all unitaries $U$ on $A\otimes B$ (values in $[0,\infty]$).
--   (ii) If $d_A\ge2$, $d_B\ge2$ and $d_A$ or $d_B$ is even, then $\max_UR_r(U)=d_A^2d_B^2/2$: some unitary attains $R_r(U)=d_A^2d_B^2/2$, and this is the supremum.
--
--   Differences from the source:
--   - correction: max_U R_r(U) = d_A²d_B²/2 for all d_A, d_B → the equality under 2 ≤ d_A, 2 ≤ d_B and (d_A even ∨ d_B even); reason: false for d_A = 1 or d_B = 1 (every unitary is a product, R_r ≡ 0 < d_A²d_B²/2); for d_A, d_B both odd the value d_A²d_B²/2 needs a Schmidt-rank-2 unitary with u_1 = u_2, i.e. a controlled unitary (Cohen–Yu 2013) whose coefficients are unequal for odd control dimension (planning numerics 3×3: 38.31 < 40.5); it holds when one dimension is even (P⊗I + (I−P)⊗W, rank P = d_A/2, tr W = 0); see DISPROOF.md, HARD.md
--   - encoding: max_U R(U‖E) and max_U R_r(U) → ⨆ over Matrix.unitaryGroup in ℝ≥0∞ in (i); in (ii) the ⨆ together with a unitary attaining the value; reason: R(U‖E) may be +∞; attainment for (i) is not used by the inequality; (ii) states attainment explicitly
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Theorem 6, p. 13

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Theorem 6, arXiv:quant-ph/0301108v1, p. 13 (corrected: the value `d_A² d_B²/2` needs
`d_A, d_B ≥ 2` and one of them even). (i) For every trace-preserving quantum operation `E` on
`A ⊗ B`, `sup_U R(U‖E) ≥ sup_U R_r(U)` (suprema over all unitaries `U`, in `[0, ∞]`).
(ii) If `d_A ≥ 2`, `d_B ≥ 2` and `d_A` or `d_B` is even, then `max_U R_r(U) = d_A² d_B²/2`:
some unitary attains `d_A² d_B²/2`, and it is the supremum. -/
theorem theorem_6 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] :
    (∀ E : MatrixMap (a × b) (a × b) ℂ, IsChannel E →
      (⨆ U : Matrix.unitaryGroup (a × b) ℂ, randomRob (adU (U : Matrix (a × b) (a × b) ℂ))) ≤
        ⨆ U : Matrix.unitaryGroup (a × b) ℂ, relRob (adU (U : Matrix (a × b) (a × b) ℂ)) E) ∧
    (2 ≤ Fintype.card a → 2 ≤ Fintype.card b → (Even (Fintype.card a) ∨ Even (Fintype.card b)) →
      (∃ U : Matrix (a × b) (a × b) ℂ, U ∈ Matrix.unitaryGroup (a × b) ℂ ∧
        randomRob (adU U) = ENNReal.ofReal ((Fintype.card a : ℝ) ^ 2 * (Fintype.card b : ℝ) ^ 2 / 2)) ∧
      (⨆ U : Matrix.unitaryGroup (a × b) ℂ, randomRob (adU (U : Matrix (a × b) (a × b) ℂ))) =
        ENNReal.ofReal ((Fintype.card a : ℝ) ^ 2 * (Fintype.card b : ℝ) ^ 2 / 2)) := by sorry

end HarrowNielsenRobust
