-- Prove2me | Theorems.hex_9a.hex_c0.Thm_PI_NRL_Xflag_mono
-- name    : PI.NRL.Xflag_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:19.442249+00:00
-- url     : https://prove2.me/theorems/9ac0d4de-0253-564d-8675-ecd8415ee0b9
-- title:
--   NRL: Xflag mono
-- statement:
--   The NRL construction uses the Xflag mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/FrameActOneAdd.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/FrameActOneAdd.lean#L16-L20

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_91.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_FrameActOneAdd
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem PI.NRL.Xflag_mono (F : LFlag S r T) (j : ℕ) : Xflag F j ≤ Xflag F (j + 1) := by sorry
