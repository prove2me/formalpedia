-- Prove2me | Theorems.hex_cb.hex_4d.Thm_Formalism_MainNotions_Pf14_LLT_eq
-- name    : Formalism.MainNotions.Pf14.LLT_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:09:00.881618+00:00
-- url     : https://prove2.me/theorems/cb4d9aa7-bd96-5b94-913d-a0a24eb09eb8
-- title:
--   Pf14: LLT eq
-- statement:
--   The Pf14 construction uses the LLT eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FlatSrc.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/FlatSrc.lean#L28-L28

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_00.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FlatSrc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial

theorem Formalism.MainNotions.Pf14.LLT_eq (n' : ℕ) : LLT n' = flatLetters (vecE n') := by sorry
