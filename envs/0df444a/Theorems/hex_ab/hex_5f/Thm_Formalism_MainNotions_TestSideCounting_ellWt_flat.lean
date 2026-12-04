-- Prove2me | Theorems.hex_ab.hex_5f.Thm_Formalism_MainNotions_TestSideCounting_ellWt_flat
-- name    : Formalism.MainNotions.TestSideCounting.ellWt_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:06.789091+00:00
-- url     : https://prove2.me/theorems/ab5f13c9-6d84-5265-82f3-182359041f56
-- title:
--   Test Side Counting: ell Wt flat
-- statement:
--   The Test Side Counting construction uses the ell Wt flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L80-L92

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

theorem Formalism.MainNotions.TestSideCounting.ellWt_flat {n' m : ℕ} (hm : 1 ≤ m) (d : Fin n' → ℕ) (s : Fin n') : ellWt (lamAt (flW (m := m) d) s) = d s := by sorry
