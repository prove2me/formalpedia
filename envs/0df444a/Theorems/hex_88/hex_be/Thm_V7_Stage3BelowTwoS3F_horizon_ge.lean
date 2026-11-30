-- Prove2me | Theorems.hex_88.hex_be.Thm_V7_Stage3BelowTwoS3F_horizon_ge
-- name    : V7.Stage3BelowTwoS3F.horizon_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:38:45.702+00:00
-- url     : https://prove2.me/theorems/88bed35a-7961-5e63-bb53-86f84026d9a9
-- title:
--   Stage3 Below Two S3 F: horizon ge
-- statement:
--   The Stage3 Below Two S3 F construction uses the horizon ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L67-L69
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L67-L69

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.horizon_ge (p eps M D : ℝ) :
    2 * Real.sqrt (M * D / ((p - 1) * eps)) ≤
      (horizon p eps M D : ℝ) := by sorry
