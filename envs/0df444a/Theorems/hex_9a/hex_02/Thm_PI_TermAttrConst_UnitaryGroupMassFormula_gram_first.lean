-- Prove2me | Theorems.hex_9a.hex_02.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gram_first
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gram_first
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:55:05.573848+00:00
-- url     : https://prove2.me/theorems/9a026f2c-5937-5ad5-88a9-4d1638ee5ac4
-- title:
--   Unitary Group Mass Formula: gram first
-- statement:
--   The Unitary Group Mass Formula construction uses the gram first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L124-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LeadMinorEMulUpper.lean#L124-L144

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

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gram_first {N : ℕ} (f g w : Fin N → S.V)
    (h : ∀ a, g a - f a ∈ Submodule.span E (f '' {c | c < a})) :
    ∃ A : Matrix (Fin N) (Fin N) E, IsLoUni A ∧
      (Matrix.of fun a b => S.hT (g a) (w b)) = A * Matrix.of fun a b => S.hT (f a) (w b) := by sorry
