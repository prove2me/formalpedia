-- Prove2me | Theorems.hex_5a.hex_b7.Thm_PI_SwSandwichOfWork_normRL
-- name    : PI.SwSandwichOfWork.normRL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:29:29.521608+00:00
-- url     : https://prove2.me/theorems/5ab75f88-2bc6-4383-b646-1fd7b61aba58
-- title:
--   Sw Sandwich Of Work: norm RL
-- statement:
--   The Sw Sandwich Of Work construction uses the norm RL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SandwichChart/UnrealifyRL.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SandwichChart/UnrealifyRL.lean#L20-L30

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_1a.hex_92.Def_Formalism_PeriodIntegrals_SwSand
import Definitions.hex_02.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_SandwichOfOfCharts
import Definitions.hex_e3.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SandwichChart_UnrealifyRL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Classical
open scoped ENNReal NNReal
open PI PI.SwSandwichOfWork
open PI.SwBig PI.SwSand
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra
variable {k r : ℕ}

theorem PI.SwSandwichOfWork.normRL : NormRL := by sorry
