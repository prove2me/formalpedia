-- Prove2me | Theorems.hex_ac.hex_00.Thm_V7_Stage3BelowTwoS3F_lpNorm_eq_transport_dist
-- name    : V7.Stage3BelowTwoS3F.lpNorm_eq_transport_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:17:47.273321+00:00
-- url     : https://prove2.me/theorems/ac004db2-5ba9-5a68-aa30-a9af03e47b49
-- title:
--   Stage3 Below Two S3 F: lp Norm eq transport dist
-- statement:
--   The Stage3 Below Two S3 F construction uses the lp Norm eq transport dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L18-L27
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L18-L27

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.lpNorm_eq_transport_dist (p : ℝ) (hp : 1 ≤ p) (x y : Point d) :
    lpNorm p (x - y) =
      dist (WithLp.toLp (ENNReal.ofReal p) x : LpSpace p d)
        (WithLp.toLp (ENNReal.ofReal p) y : LpSpace p d) := by sorry
