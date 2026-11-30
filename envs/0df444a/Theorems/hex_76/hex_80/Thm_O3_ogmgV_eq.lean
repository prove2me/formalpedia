-- Prove2me | Theorems.hex_76.hex_80.Thm_O3_ogmgV_eq
-- name    : O3.ogmgV_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:52.929382+00:00
-- url     : https://prove2.me/theorems/7680efc9-c0de-494c-924b-9d388a69e04e
-- title:
--   O3: ogmg V eq
-- statement:
--   The O3 construction uses the ogmg V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L105-L106
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L105-L106

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgV_eq (cfg : OGMGExecutionConfig d) (i : ℕ) :
    ogmgV cfg i = (ogmgState cfg i).current - cfg.M⁻¹ • ogmgGradient cfg i := by sorry
