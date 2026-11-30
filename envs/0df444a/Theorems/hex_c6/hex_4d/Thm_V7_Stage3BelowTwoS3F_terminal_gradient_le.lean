-- Prove2me | Theorems.hex_c6.hex_4d.Thm_V7_Stage3BelowTwoS3F_terminal_gradient_le
-- name    : V7.Stage3BelowTwoS3F.terminal_gradient_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:52:33.437259+00:00
-- url     : https://prove2.me/theorems/c64d3ef6-07e8-4608-ba41-997aff11a6e8
-- title:
--   Stage3 Below Two S3 F: terminal gradient le
-- statement:
--   The Stage3 Below Two S3 F construction uses the terminal gradient le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L94-L331
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/AnalyticBridge.lean#L94-L331

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.terminal_gradient_le (p eps M D : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (inst : PositiveInstance p d x0) (hDR : inst.R ≤ D)
    (hP : ∀ k < horizon p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 inst.oracle k)
      (phaseOneObs p eps M D x0 inst.oracle (k + 1)))
    (hQ : ∀ k < horizon p eps M D, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 inst.oracle k)
      (phaseTwoObs p eps M D x0 inst.oracle (k + 1))) :
    lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 inst.oracle (horizon p eps M D)).gradient ≤ eps := by sorry
