-- Prove2me | Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
-- name    : O3.ogmgObservation_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:37.841834+00:00
-- url     : https://prove2.me/theorems/af93c417-ee59-434e-93f2-64871c6cd332
-- title:
--   O3: ogmg Observation point
-- statement:
--   The O3 construction uses the ogmg Observation point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L93-L94
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L93-L94

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgObservation_point (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgObservation cfg i).point = (ogmgState cfg i).current := by sorry

attribute [defeq] O3.ogmgObservation_point
