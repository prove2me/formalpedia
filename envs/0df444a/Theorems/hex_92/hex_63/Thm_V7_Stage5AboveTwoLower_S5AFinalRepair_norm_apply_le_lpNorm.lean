-- Prove2me | Theorems.hex_92.hex_63.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_apply_le_lpNorm
-- name    : V7.Stage5AboveTwoLower.S5AFinalRepair.norm_apply_le_lpNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:16:47.946606+00:00
-- url     : https://prove2.me/theorems/92639658-0cc1-4a5f-beec-44d03d535b82
-- title:
--   S5 AFinal Repair: norm apply le lp Norm
-- statement:
--   Every coordinate is bounded by the literal finite-dimensional `ell_s`
--   norm.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L40-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5AFinalRepair/OriginFrechet.lean#L40-L48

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

theorem V7.Stage5AboveTwoLower.S5AFinalRepair.norm_apply_le_lpNorm {s : ℝ} (hs : 1 ≤ s) {d : ℕ}
    (x : Point d) (i : Fin d) : |x i| ≤ O3.lpNorm s x := by sorry
