-- Prove2me | Theorems.hex_8a.hex_83.Thm_V7_Stage3BelowTwoS3F_primal_queried_at
-- name    : V7.Stage3BelowTwoS3F.primal_queried_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:55:22.324122+00:00
-- url     : https://prove2.me/theorems/8a834433-810f-5286-b578-b3a23cf5ab57
-- title:
--   Stage3 Below Two S3 F: primal queried at
-- statement:
--   The Stage3 Below Two S3 F construction uses the primal queried at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/PrimalTrajectory.lean#L98-L102
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/PrimalTrajectory.lean#L98-L102

import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.primal_queried_at (p : ℝ) (n : ℕ) (oracle : PairOracle d)
    (k : ℕ) (hk : k ≤ n) :
    QueriedAt (primalTrace p n oracle) k (primalState p n oracle k).x := by sorry
