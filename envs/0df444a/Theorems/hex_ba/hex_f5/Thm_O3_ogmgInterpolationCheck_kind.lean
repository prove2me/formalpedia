-- Prove2me | Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
-- name    : O3.ogmgInterpolationCheck_kind
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:14.639448+00:00
-- url     : https://prove2.me/theorems/baf5fe54-d6db-49f9-aab3-e3aefbfd21aa
-- title:
--   O3: ogmg Interpolation Check kind
-- statement:
--   The O3 construction uses the ogmg Interpolation Check kind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L322-L324
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L322-L324

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgInterpolationCheck_kind
    (cfg : OGMGExecutionConfig d) (i j : Fin (cfg.horizon + 1)) :
    (ogmgInterpolationCheck cfg i j).kind = .interpolation := by sorry

attribute [defeq] O3.ogmgInterpolationCheck_kind
