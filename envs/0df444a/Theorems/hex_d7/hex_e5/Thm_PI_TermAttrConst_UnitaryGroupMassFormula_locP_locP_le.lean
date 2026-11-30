-- Prove2me | Theorems.hex_d7.hex_e5.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_locP_locP_le
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.locP_locP_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:21:39.545376+00:00
-- url     : https://prove2.me/theorems/d7e54653-5262-57a9-ba6c-f07d693dd132
-- title:
--   Unitary Group Mass Formula: loc P loc P le
-- statement:
--   The Unitary Group Mass Formula construction uses the loc P loc P le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L43-L48

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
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
variable (p : Ideal (𝓞 E)) [p.IsPrime]

theorem PI.TermAttrConst.UnitaryGroupMassFormula.locP_locP_le (L : Submodule (𝓞 E) S.V) :
    Formalism.HermitianLatticesTheory.localization₂ p (Formalism.HermitianLatticesTheory.localization₂ p L) ≤ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry
