-- Prove2me | Theorems.hex_ce.hex_60.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_genericity_constant_double_cosets
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.genericity_constant_double_cosets
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:11:29.756434+00:00
-- url     : https://prove2.me/theorems/ce60c563-43dd-5780-bae6-00513059b48f
-- title:
--   Unitary Group Mass Formula: genericity constant double cosets
-- statement:
--   The Unitary Group Mass Formula construction uses the genericity constant double cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GenericityConstantDoubleCosets.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GenericityConstantDoubleCosets.lean#L54-L57

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermAttrConst.UnitaryGroupMassFormula.genericity_constant_double_cosets : GenericityConstantDoubleCosets := by sorry
