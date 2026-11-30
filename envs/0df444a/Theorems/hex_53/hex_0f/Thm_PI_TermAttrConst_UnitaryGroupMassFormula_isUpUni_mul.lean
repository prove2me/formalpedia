-- Prove2me | Theorems.hex_53.hex_0f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isUpUni_mul
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.isUpUni_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:56:09.738263+00:00
-- url     : https://prove2.me/theorems/530fde32-8cb9-4d14-b35d-656d311649ce
-- title:
--   Unitary Group Mass Formula: is Up Uni mul
-- statement:
--   The Unitary Group Mass Formula construction uses the is Up Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L84-L86

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_a1.hex_a5.Thm_GlobalTheory_UpperUnipotentProductInertiaEigenvalues_isUpUni_mul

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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {K : Type*} [CommRing K]

theorem PI.TermAttrConst.UnitaryGroupMassFormula.isUpUni_mul {N : ℕ} {U B : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) (hB : IsUpUni B) :
    IsUpUni (U * B) := by sorry
