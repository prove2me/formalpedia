-- Prove2me | Theorems.hex_6e.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_T0_card_upMono
-- name    : ReciprocityTheory.ChartRestriction.G.T0.card_upMono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T05:27:12.596328+00:00
-- url     : https://prove2.me/theorems/6ed5ee44-154a-4ea9-9af3-27decea6ca43
-- title:
--   T0: card up Mono
-- statement:
--   The T0 construction uses the card up Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/UpMkApplyInl.lean#L49-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/UpMkApplyInl.lean#L49-L74

import Definitions.hex_2e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_NormLineSectionPow
import Definitions.hex_9b.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_UpMkApplyInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0

theorem ReciprocityTheory.ChartRestriction.G.T0.card_upMono (D N n n' : ℕ) : (upMono D N n n').card = cardUX D N n n' := by sorry
