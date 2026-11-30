-- Prove2me | Theorems.hex_d4.hex_5d.Thm_PI_UnitaryGroupMassFormula_AlgWtDualEx_unitaryOfMatch
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualEx.unitaryOfMatch
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:56.462357+00:00
-- url     : https://prove2.me/theorems/d45dcaef-98af-462e-8e1b-00b0a13ae02d
-- title:
--   Alg Wt Dual Ex: unitary Of Match
-- statement:
--   The Alg Wt Dual Ex construction uses the unitary Of Match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/IncludeInjective.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/IncludeInjective.lean#L36-L52

import Definitions.hex_84.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_Development
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualEx
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L

theorem PI.UnitaryGroupMassFormula.AlgWtDualEx.unitaryOfMatch : UnitaryOfMatch L n := by sorry
