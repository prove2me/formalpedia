-- Prove2me | Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
-- name    : O3.ogmgAllInterpolationChecks_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:14.165783+00:00
-- url     : https://prove2.me/theorems/97cafe61-166f-56fc-a360-17a533937295
-- title:
--   O3: ogmg All Interpolation Checks length
-- statement:
--   The O3 construction uses the ogmg All Interpolation Checks length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L316-L320
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L316-L320

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgAllInterpolationChecks_length
    (cfg : OGMGExecutionConfig d) :
    (ogmgAllInterpolationChecks cfg).length =
      (cfg.horizon + 1) * (cfg.horizon + 1) := by sorry
