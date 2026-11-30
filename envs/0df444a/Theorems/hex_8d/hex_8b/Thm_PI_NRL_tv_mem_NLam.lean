-- Prove2me | Theorems.hex_8d.hex_8b.Thm_PI_NRL_tv_mem_NLam
-- name    : PI.NRL.tv_mem_NLam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:45:23.075789+00:00
-- url     : https://prove2.me/theorems/8d8b7f8c-8f06-5b48-b030-c7b218b9b8ef
-- title:
--   NRL: tv mem NLam
-- statement:
--   The NRL construction uses the tv mem NLam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L116-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/ActsByFrameAct.lean#L116-L162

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
variable {r : ℕ} {T : E}

theorem PI.NRL.tv_mem_NLam (Λ : Submodule (𝓞 E) S.V) (hint : IntLat Λ) (F : LFlag S r T) (a : Fin r)
    (hea : F.fl.e a ∈ Λ) (v : S.V) (hv : v ∈ Λ) (hperp : ∀ i : Fin r, i ≤ a → S.hT v (F.fl.e i) = 0)
    (l : 𝓞 E) (hl : (l : E) + star (l : E) = -S.hT v v) (hee hev hve) :
    tvEquiv (F.fl.e a) v (l : E) hee hev hve ∈ NLam Λ F := by sorry
