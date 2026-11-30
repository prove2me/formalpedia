-- Prove2me | Theorems.hex_86.hex_e6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_OLC_complete_max
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.OLC.complete_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:19:45.335418+00:00
-- url     : https://prove2.me/theorems/86e6a7cc-9ce4-5a7d-bb5b-989187deae74
-- title:
--   OLC: complete max
-- statement:
--   The OLC construction uses the complete max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IsAdicCompleteOfLe.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/IsAdicCompleteOfLe.lean#L31-L52

import Mathlib
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_2b.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LMemMaxOL
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.OLC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.OLC.complete_max {l : ℕ} [Fact l.Prime] (LL : FinExt l) :
    IsAdicComplete (IsLocalRing.maximalIdeal ↥(OL LL)) ↥(OL LL) := by sorry
