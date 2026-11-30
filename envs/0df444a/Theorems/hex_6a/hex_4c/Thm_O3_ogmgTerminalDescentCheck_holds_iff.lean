-- Prove2me | Theorems.hex_6a.hex_4c.Thm_O3_ogmgTerminalDescentCheck_holds_iff
-- name    : O3.ogmgTerminalDescentCheck_holds_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:27.469801+00:00
-- url     : https://prove2.me/theorems/6a4cdbd5-b43e-51dc-9d4d-4fb062c1f8cd
-- title:
--   O3: ogmg Terminal Descent Check holds iff
-- statement:
--   The O3 construction uses the ogmg Terminal Descent Check holds iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L354-L366
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L354-L366

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgTerminalDescentCheck_holds_iff
    (cfg : OGMGExecutionConfig d) :
    (ogmgTerminalDescentCheck cfg).Holds ↔
      (ogmgTerminalObservation cfg).value ≤
        (ogmgObservation cfg cfg.horizon).value +
          pairing (ogmgGradient cfg cfg.horizon)
            (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current) +
          (cfg.M / 2) *
            (lpNorm 2
              (ogmgV cfg cfg.horizon - (ogmgState cfg cfg.horizon).current)) ^
              (2 : ℕ) := by sorry
