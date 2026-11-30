-- Prove2me | Theorems.hex_7f.hex_88.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1558_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1558_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:25:58.521538+00:00
-- url     : https://prove2.me/theorems/7f885b6d-20ba-4cb9-84be-c2030d6e3c63
-- title:
--   Hlawka rectangular localization block 3 on [4611/1024,4613/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1558_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4611/1024 : ℝ) ≤ p) (hpb : p ≤ (4613/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (10441491/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11081/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1994/3125 : ℝ) ≤ X j i ∧ X j i ≤ -(11769/20000 : ℝ) else (80799/100000 : ℝ) ≤ X j i ∧ X j i ≤ (21573/25000 : ℝ) := by sorry
