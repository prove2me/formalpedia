-- Prove2me | Theorems.hex_c2.hex_65.Thm_ReciprocityTheory_MultiplicativeHeights_sb_real_bounds
-- name    : ReciprocityTheory.MultiplicativeHeights.sb_real_bounds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:05:41.54962+00:00
-- url     : https://prove2.me/theorems/c2659f11-e7e3-4093-8d36-f70b0cb1b9ab
-- title:
--   Multiplicative Heights: sb real bounds
-- statement:
--   The Multiplicative Heights construction uses the sb real bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ShareBallB.lean#L163-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ShareBallB.lean#L163-L189

import Definitions.hex_35.hex_0d.Def_ReciprocityTheory_SemistableReduction_ShareBallA
import Definitions.hex_33.hex_86.Def_ReciprocityTheory_SemistableReduction_ShareBallB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix

theorem ReciprocityTheory.MultiplicativeHeights.sb_real_bounds (a b c d s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hs1 : s < 1) (hba : b ≤ s * a) (hcd : c ≤ s * d) (h1 : |t| ≤ a * c)
    (h2 : |t| ≤ b * d) :
    0 ≤ s * (a ^ 2 + d ^ 2) + b ^ 2 + c ^ 2 + 2 * (1 + s) * t ∧
      0 ≤ s * (a ^ 2 + d ^ 2) - (b ^ 2 + c ^ 2) - 2 * (1 - s) * t := by sorry
