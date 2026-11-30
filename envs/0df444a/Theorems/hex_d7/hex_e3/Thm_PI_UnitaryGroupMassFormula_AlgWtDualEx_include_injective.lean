-- Prove2me | Theorems.hex_d7.hex_e3.Thm_PI_UnitaryGroupMassFormula_AlgWtDualEx_include_injective
-- name    : PI.UnitaryGroupMassFormula.AlgWtDualEx.include_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:11.841373+00:00
-- url     : https://prove2.me/theorems/d7e3bb5b-3b70-4a61-8755-5e0e4dc95902
-- title:
--   Alg Wt Dual Ex: include injective
-- statement:
--   The Alg Wt Dual Ex construction uses the include injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/IncludeInjective.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeightDualExistence/IncludeInjective.lean#L32-L34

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

theorem PI.UnitaryGroupMassFormula.AlgWtDualEx.include_injective :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) := by sorry
