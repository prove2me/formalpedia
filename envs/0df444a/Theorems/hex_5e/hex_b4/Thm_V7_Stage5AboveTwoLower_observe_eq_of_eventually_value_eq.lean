-- Prove2me | Theorems.hex_5e.hex_b4.Thm_V7_Stage5AboveTwoLower_observe_eq_of_eventually_value_eq
-- name    : V7.Stage5AboveTwoLower.observe_eq_of_eventually_value_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:59:17.4818+00:00
-- url     : https://prove2.me/theorems/5eb46e22-7f6b-5068-bdcf-10882b8efb51
-- title:
--   Stage5 Above Two Lower: observe eq of eventually value eq
-- statement:
--   Once two differentiable smoothing values agree on a neighbourhood, their
--   exact value-gradient observations agree at the centre.  Thus the analytic
--   content of exact-pair locality is precisely neighbourhood stability of the
--   infimal convolution, not a separate gradient oracle assumption.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/LocalityBridge.lean#L9-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/LocalityBridge.lean#L9-L26

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.observe_eq_of_eventually_value_eq {d : ℕ} (oracle₁ oracle₂ : PairOracle d)
    (x : Point d) (hgrad₁ : O3.IsCoordinateGradient oracle₁.value oracle₁.gradient)
    (hgrad₂ : O3.IsCoordinateGradient oracle₂.value oracle₂.gradient)
    (hlocal : oracle₁.value =ᶠ[nhds x] oracle₂.value) :
    oracle₁.observe x = oracle₂.observe x := by sorry
