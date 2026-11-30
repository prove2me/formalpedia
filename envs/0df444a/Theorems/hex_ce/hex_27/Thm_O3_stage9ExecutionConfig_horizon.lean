-- Prove2me | Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
-- name    : O3.stage9ExecutionConfig_horizon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:58.696244+00:00
-- url     : https://prove2.me/theorems/ce27be05-172d-465e-86bc-6ba3aa9ca9db
-- title:
--   O3: stage9 Execution Config horizon
-- statement:
--   The O3 construction uses the stage9 Execution Config horizon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L43-L45
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L43-L45

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9ExecutionConfig_horizon {d : ℕ} (n : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) :
    (stage9ExecutionConfig n oracle M U).horizon = n := by sorry

attribute [defeq] O3.stage9ExecutionConfig_horizon
