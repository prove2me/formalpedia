-- Prove2me | Theorems.hex_5b.hex_67.Thm_V7_Stage3BelowTwoS3F_dualR_succ
-- name    : V7.Stage3BelowTwoS3F.dualR_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:37:42.258342+00:00
-- url     : https://prove2.me/theorems/5b670e28-8487-48d8-b1fd-fdf40552a315
-- title:
--   Stage3 Below Two S3 F: dual R succ
-- statement:
--   The Stage3 Below Two S3 F construction uses the dual R succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L41-L57
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L41-L57

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.dualR_succ (p : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    dualR p n oracle (k + 1) =
      dualR p n oracle k -
        weightedSum (k + 2) (fun i => coeffB n (n - i) (n - 1 - k))
          (fun i => oracle.gradient (dualQ p n oracle i)) := by sorry
