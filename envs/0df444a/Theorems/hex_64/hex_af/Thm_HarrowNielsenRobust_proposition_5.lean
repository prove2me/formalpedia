-- Prove2me | Theorems.hex_64.hex_af.Thm_HarrowNielsenRobust_proposition_5
-- name    : HarrowNielsenRobust.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:51.107862+00:00
-- url     : https://prove2.me/theorems/64afe117-6f5b-5d16-be62-dd4c004099e8
-- title:
--   Proposition 5 — chaining: $R_r(\mathcal E_1\circ\mathcal E_2)\le R_r(\mathcal E_1)+R_r(\mathcal E_2)+R_r(\mathcal E_1)R_r(\mathcal E_2)$
-- statement:
--   Let $\mathcal E_1$ be a doubly stochastic quantum operation (trace-preserving and unital, $\mathcal E_1(I)=I$) and $\mathcal E_2$ a trace-preserving quantum operation on $A\otimes B$. Then
--   $$R_r(\mathcal E_1\circ\mathcal E_2)\le R_r(\mathcal E_1)+R_r(\mathcal E_2)+R_r(\mathcal E_1)R_r(\mathcal E_2).\qquad(63)$$
--
--   Differences from the source:
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Proposition 5, p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Proposition 5 (chaining for random robustness), Eq. (63), arXiv:quant-ph/0301108v1, p. 10. Let
`E₁` be doubly stochastic (trace-preserving and unital, `E₁(I) = I`) and `E₂` trace-preserving. Then
`R_r(E₁ ∘ E₂) ≤ R_r(E₁) + R_r(E₂) + R_r(E₁) R_r(E₂)`. -/
theorem proposition_5 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E₁ E₂ : MatrixMap (a × b) (a × b) ℂ) (h₁ : IsChannel E₁)
    (hunital : E₁ 1 = 1) (h₂ : IsChannel E₂) :
    randomRob (E₁ ∘ₗ E₂) ≤ randomRob E₁ + randomRob E₂ + randomRob E₁ * randomRob E₂ := by sorry

end HarrowNielsenRobust
