-- Prove2me | Theorems.hex_7c.hex_83.Thm_Formalism_MainNotions_TestSideCounting_lastIdx_eq
-- name    : Formalism.MainNotions.TestSideCounting.lastIdx_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:49:05.690157+00:00
-- url     : https://prove2.me/theorems/7c83a8e4-4077-54a2-865e-0c79cab26693
-- title:
--   Test Side Counting: last Idx eq
-- statement:
--   The Test Side Counting construction uses the last Idx eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L74-L75

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.lastIdx_eq (m : ℕ) : lastIdx (m + 1) = Fin.last m := by sorry
