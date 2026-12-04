-- Prove2me | Theorems.hex_71.hex_4d.Thm_Formalism_MainNotions_TestSideCounting_card_lt_le
-- name    : Formalism.MainNotions.TestSideCounting.card_lt_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:06.16034+00:00
-- url     : https://prove2.me/theorems/714d177a-6924-56d3-97f8-cb15ff571945
-- title:
--   Test Side Counting: card lt le
-- statement:
--   The Test Side Counting construction uses the card lt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfTop.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestCloudBOfTop.lean#L51-L56

import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Definitions.hex_88.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTop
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.card_lt_le (m r : ℕ) : (Finset.univ.filter fun a : Fin (m + 1) => a.val < r).card ≤ r := by sorry
