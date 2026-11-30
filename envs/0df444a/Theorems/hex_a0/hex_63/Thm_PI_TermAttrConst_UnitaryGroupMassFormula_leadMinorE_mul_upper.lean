-- Prove2me | Theorems.hex_a0.hex_63.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_leadMinorE_mul_upper
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_mul_upper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:34.862588+00:00
-- url     : https://prove2.me/theorems/a0636e2c-4109-586c-9e44-730914faaf8c
-- title:
--   Unitary Group Mass Formula: lead Minor E mul upper
-- statement:
--   The Unitary Group Mass Formula construction uses the lead Minor E mul upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L103-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L103-L110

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.leadMinorE_mul_upper {N : ℕ} (Z B : Matrix (Fin N) (Fin N) E) (hB : IsUpUni B) (l : ℕ) :
    leadMinorE (Z * B) l = leadMinorE Z l := by sorry
