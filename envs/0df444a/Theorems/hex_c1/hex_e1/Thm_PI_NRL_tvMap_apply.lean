-- Prove2me | Theorems.hex_c1.hex_e1.Thm_PI_NRL_tvMap_apply
-- name    : PI.NRL.tvMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:00:40.808148+00:00
-- url     : https://prove2.me/theorems/c1e15d62-3e43-4f17-9461-999c601a24d4
-- title:
--   NRL: tv Map apply
-- statement:
--   The NRL construction uses the tv Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/TvMapApply.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/TvMapApply.lean#L17-L20

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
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

theorem PI.NRL.tvMap_apply (e v : S.V) (l : E) (y : S.V) :
    tvMap e v l y = y + S.hT v y • e - S.hT e y • v + (l * S.hT e y) • e := by sorry
