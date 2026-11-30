-- Prove2me | Theorems.hex_89.hex_13.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sub_mul_lower
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.sub_mul_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:50:18.797402+00:00
-- url     : https://prove2.me/theorems/89134f57-a1f2-5b89-834c-e128870db04e
-- title:
--   Unitary Group Mass Formula: sub mul lower
-- statement:
--   The Unitary Group Mass Formula construction uses the sub mul lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L18-L35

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

theorem PI.TermAttrConst.UnitaryGroupMassFormula.sub_mul_lower {N l : ℕ} (h : l ≤ N) (A Z : Matrix (Fin N) (Fin N) K)
    (hA : ∀ a c : Fin N, a < c → A a c = 0) :
    (A * Z).submatrix (Fin.castLE h) (Fin.castLE h) =
      A.submatrix (Fin.castLE h) (Fin.castLE h) * Z.submatrix (Fin.castLE h) (Fin.castLE h) := by sorry
