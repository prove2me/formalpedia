-- Prove2me | Theorems.hex_8a.hex_a7.Thm_V7_Stage3BelowTwoS3F_cocoPairHolds_exact_iff
-- name    : V7.Stage3BelowTwoS3F.cocoPairHolds_exact_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:18:06.916345+00:00
-- url     : https://prove2.me/theorems/8aa78522-1f93-5d18-9bba-a65ad432a25c
-- title:
--   Stage3 Below Two S3 F: coco Pair Holds exact iff
-- statement:
--   The Stage3 Below Two S3 F construction uses the coco Pair Holds exact iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L88-L92
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L88-L92

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.cocoPairHolds_exact_iff (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) :
    cocoPairHolds p M (oracle.observe x) (oracle.observe y) ↔
      CocoercivityGuard p M oracle x y := by sorry
