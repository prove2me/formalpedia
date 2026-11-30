-- Prove2me | Theorems.hex_60.hex_a1.Thm_O3_ogmgExecutionTrace_terminal_queried
-- name    : O3.ogmgExecutionTrace_terminal_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:43:58.884348+00:00
-- url     : https://prove2.me/theorems/60a12417-8d94-53de-bae8-43c7c393e64f
-- title:
--   O3: ogmg Execution Trace terminal queried
-- statement:
--   The additional terminal point `v_n` is genuinely queried.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L256-L259
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L256-L259

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgExecutionTrace_terminal_queried (cfg : OGMGExecutionConfig d) :
    WasQueried (ogmgExecutionTrace cfg) (ogmgV cfg cfg.horizon) := by sorry
