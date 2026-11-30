-- Prove2me | Theorems.hex_d3.hex_1b.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_rpow_isLittleO_id
-- name    : V7.Stage5AboveTwoLower.S5AFinalRepair.norm_rpow_isLittleO_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:28:23.244416+00:00
-- url     : https://prove2.me/theorems/d31b4446-0ede-577c-a66a-919337c32ccd
-- title:
--   S5 AFinal Repair: norm rpow is Little O id
-- statement:
--   For any normed real vector space, a real power of the norm with exponent
--   strictly larger than one is little-o of the identity at the origin.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L136-L153
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L136-L153

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair

theorem V7.Stage5AboveTwoLower.S5AFinalRepair.norm_rpow_isLittleO_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 1 < a) :
    (fun x : E ↦ ‖x‖ ^ a) =o[nhds 0] (fun x : E ↦ x) := by sorry
