-- Prove2me | Theorems.hex_76.hex_21.Thm_PI_UnitaryGroupMassFormula_HwConjInf_densStep_of
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.densStep_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:28:27.990487+00:00
-- url     : https://prove2.me/theorems/762134b4-e19b-45b6-aabd-a30eb90737e9
-- title:
--   Hw Conj Inf: dens Step of
-- statement:
--   The Hw Conj Inf construction uses the dens Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensStepOf.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensStepOf.lean#L28-L29

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_60.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensStepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf

theorem PI.UnitaryGroupMassFormula.HwConjInf.densStep_of (ha : DensA) (hb : DensB) : DensStep := by sorry
