-- Prove2me | Theorems.hex_7d.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1297_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1297_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:24:18.631619+00:00
-- url     : https://prove2.me/theorems/7d98c0e8-077c-412f-abad-d87a9bb8cb2f
-- title:
--   Hlawka rectangular localization block 4 on [133/32,4257/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1297_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (4257/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9559889/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3669/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11041/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1571/2500 : ℝ) ≤ X j i ∧ X j i ≤ -(11771/20000 : ℝ) else (79687/100000 : ℝ) ≤ X j i ∧ X j i ≤ (3367/4000 : ℝ) := by sorry
