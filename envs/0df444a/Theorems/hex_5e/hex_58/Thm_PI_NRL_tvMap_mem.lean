-- Prove2me | Theorems.hex_5e.hex_58.Thm_PI_NRL_tvMap_mem
-- name    : PI.NRL.tvMap_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:45:17.639056+00:00
-- url     : https://prove2.me/theorems/5e5865b3-9f6d-5e35-9ffc-7e77b86bd4aa
-- title:
--   NRL: tv Map mem
-- statement:
--   The NRL construction uses the tv Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L40-L47

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.NRL.tvMap_mem {Λ : Submodule (𝓞 E) S.V} (hint : IntLat Λ) {e v : S.V} (he : e ∈ Λ) (hv : v ∈ Λ)
    (l : 𝓞 E) {y : S.V} (hy : y ∈ Λ) : tvMap e v (l : E) y ∈ Λ := by sorry
