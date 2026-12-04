-- Prove2me | Theorems.hex_b3.hex_7f.Thm_Formalism_MainNotions_TestSideCounting_sizeStep
-- name    : Formalism.MainNotions.TestSideCounting.sizeStep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:49:07.073613+00:00
-- url     : https://prove2.me/theorems/b37f6fbc-4fbd-5403-a315-f57db9d1540e
-- title:
--   Test Side Counting: size Step
-- statement:
--   The Test Side Counting construction uses the size Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L94-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L94-L166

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

theorem Formalism.MainNotions.TestSideCounting.sizeStep (C : ℝ) (hC : 2 ≤ C) : SizeStep C 4 := by sorry
