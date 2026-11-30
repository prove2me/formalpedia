-- Prove2me | Theorems.hex_a8.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1565_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1565_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:26:46.44679+00:00
-- url     : https://prove2.me/theorems/a8d2b6bd-734f-4a6c-ae51-65b798aaff79
-- title:
--   Hlawka rectangular localization block 3 on [4625/1024,4627/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1565_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4625/1024 : ℝ) ≤ p) (hpb : p ≤ (4627/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (83813091/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2221/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3191/5000 : ℝ) ≤ X j i ∧ X j i ≤ -(58879/100000 : ℝ) else (8087/10000 : ℝ) ≤ X j i ∧ X j i ≤ (2698/3125 : ℝ) := by sorry
