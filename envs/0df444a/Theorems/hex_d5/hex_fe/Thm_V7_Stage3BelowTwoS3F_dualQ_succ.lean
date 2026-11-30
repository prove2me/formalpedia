-- Prove2me | Theorems.hex_d5.hex_fe.Thm_V7_Stage3BelowTwoS3F_dualQ_succ
-- name    : V7.Stage3BelowTwoS3F.dualQ_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:21:56.322177+00:00
-- url     : https://prove2.me/theorems/d5fe3e41-efd5-478c-a367-47cd2334e895
-- title:
--   Stage3 Below Two S3 F: dual Q succ
-- statement:
--   The Stage3 Below Two S3 F construction uses the dual Q succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L35-L39
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean#L35-L39

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F

theorem V7.Stage3BelowTwoS3F.dualQ_succ (p : ℝ) (n k : ℕ) (oracle : PairOracle d) :
    dualQ p n oracle (k + 1) =
      dualQ p n oracle k -
        increment n (n - 1 - k) • belowMirrorMap p (dualR p n oracle k) := by sorry
