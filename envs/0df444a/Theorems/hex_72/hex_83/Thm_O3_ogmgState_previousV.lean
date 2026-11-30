-- Prove2me | Theorems.hex_72.hex_83.Thm_O3_ogmgState_previousV
-- name    : O3.ogmgState_previousV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:43:51.017817+00:00
-- url     : https://prove2.me/theorems/7283f1cc-4dab-4382-96c8-a34e96170b3a
-- title:
--   O3: ogmg State previous V
-- statement:
--   For every positive index the stored predecessor is the actual preceding
--   gradient point.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L229-L231
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L229-L231

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgState_previousV (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgState cfg (i + 1)).previousV = ogmgV cfg i := by sorry
