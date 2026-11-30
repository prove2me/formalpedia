-- Prove2me | Theorems.hex_bb.hex_19.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isLoUni_mul
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.isLoUni_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:08:23.239876+00:00
-- url     : https://prove2.me/theorems/bb197223-a241-442b-8f7b-69909df6fd84
-- title:
--   Unitary Group Mass Formula: is Lo Uni mul
-- statement:
--   The Unitary Group Mass Formula construction uses the is Lo Uni mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L66-L82

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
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

theorem PI.TermAttrConst.UnitaryGroupMassFormula.isLoUni_mul {N : ℕ} {A L : Matrix (Fin N) (Fin N) K} (hA : IsLoUni A) (hL : IsLoUni L) :
    IsLoUni (A * L) := by sorry
