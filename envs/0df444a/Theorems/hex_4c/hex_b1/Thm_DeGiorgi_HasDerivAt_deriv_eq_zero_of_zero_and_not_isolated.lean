-- Prove2me | Theorems.hex_4c.hex_b1.Thm_DeGiorgi_HasDerivAt_deriv_eq_zero_of_zero_and_not_isolated
-- name    : DeGiorgi.HasDerivAt.deriv_eq_zero_of_zero_and_not_isolated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:28.843165+00:00
-- url     : https://prove2.me/theorems/4cb1c076-e426-56d6-8846-e1eed86338db
-- title:
--   Has Deriv At: deriv eq zero of zero and not isolated
-- statement:
--   Contrapositive: at a non-isolated zero where `f` is differentiable, `f'(x) = 0`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L57-L64
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L57-L64

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.HasDerivAt.deriv_eq_zero_of_zero_and_not_isolated {f : ℝ → ℝ} {x c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0)
    (hni : ∀ δ > 0, ∃ y, y ≠ x ∧ |y - x| < δ ∧ f y = 0) :
    c = 0 := by sorry
