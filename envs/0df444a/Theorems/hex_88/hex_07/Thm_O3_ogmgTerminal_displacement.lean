-- Prove2me | Theorems.hex_88.hex_07.Thm_O3_ogmgTerminal_displacement
-- name    : O3.ogmgTerminal_displacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:44.808792+00:00
-- url     : https://prove2.me/theorems/88073f73-9875-5e78-a981-8a7a4f2b377a
-- title:
--   O3: ogmg Terminal displacement
-- statement:
--   Exact displacement of the queried terminal gradient point.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L369-L374
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L369-L374

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgTerminal_displacement (cfg : OGMGExecutionConfig d) :
    ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current =
      (-cfg.M⁻¹) • ogmgGradient cfg cfg.horizon := by sorry
