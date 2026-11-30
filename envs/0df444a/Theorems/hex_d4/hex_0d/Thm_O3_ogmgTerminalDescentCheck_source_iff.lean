-- Prove2me | Theorems.hex_d4.hex_0d.Thm_O3_ogmgTerminalDescentCheck_source_iff
-- name    : O3.ogmgTerminalDescentCheck_source_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:44.840373+00:00
-- url     : https://prove2.me/theorems/d40d70c2-8ea3-461f-8de5-863d4b9f956e
-- title:
--   O3: ogmg Terminal Descent Check source iff
-- statement:
--   With `M>0`, the actual queried upper-model check at `v_n=u_n-g_n/M`
--   is exactly the terminal descent inequality printed in the source.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L386-L433
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L386-L433

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgTerminalDescentCheck_source_iff
    (cfg : OGMGExecutionConfig d) (hM : 0 < cfg.M) :
    (ogmgTerminalDescentCheck cfg).Holds ↔
      (ogmgTerminalObservation cfg).value ≤
        (ogmgObservation cfg cfg.horizon).value -
          (lpNorm 2 (ogmgGradient cfg cfg.horizon)) ^ (2 : ℕ) /
            (2 * cfg.M) := by sorry
