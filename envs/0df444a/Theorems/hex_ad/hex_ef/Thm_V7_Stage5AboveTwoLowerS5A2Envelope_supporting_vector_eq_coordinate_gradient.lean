-- Prove2me | Theorems.hex_ad.hex_ef.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_supporting_vector_eq_coordinate_gradient
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.supporting_vector_eq_coordinate_gradient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:12:21.759928+00:00
-- url     : https://prove2.me/theorems/adef7783-3823-448c-9e12-238b4b1fcbbe
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: supporting vector eq coordinate gradient
-- statement:
--   A global supporting vector of a genuinely differentiable value is its
--   actual coordinate gradient.  This is Fermat's theorem applied after removing
--   the supporting affine functional.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L84-L111
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OutsideGradient.lean#L84-L111

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume

theorem V7.Stage5AboveTwoLowerS5A2Envelope.supporting_vector_eq_coordinate_gradient
    (f : Point d → ℝ) (gradient : Point d → Point d) (x g : Point d)
    (hgradient : O3.IsCoordinateGradient f gradient)
    (hsupport : ∀ z, f x + O3.pairing g (z - x) ≤ f z) :
    g = gradient x := by sorry
