-- Prove2me | Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
-- name    : O3.ogmgGradient_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:59.029912+00:00
-- url     : https://prove2.me/theorems/bcd50d9c-0309-4343-9fee-669856931883
-- title:
--   O3: ogmg Gradient eq
-- statement:
--   The O3 construction uses the ogmg Gradient eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L102-L103
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L102-L103

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgGradient_eq (cfg : OGMGExecutionConfig d) (i : ℕ) :
    ogmgGradient cfg i = cfg.oracle.gradient (ogmgState cfg i).current := by sorry

attribute [defeq] O3.ogmgGradient_eq
