-- Prove2me | Theorems.hex_a4.hex_a6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1754_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1754_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:01:15.605364+00:00
-- url     : https://prove2.me/theorems/a4a68e05-2701-45a8-a85d-7618d10164ae
-- title:
--   Hlawka rectangular localization block 1 on [5823/1024,5839/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1754_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5823/1024 : ℝ) ≤ p) (hpb : p ≤ (5839/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (216963139/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9089/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (8949/50000 : ℝ)*pair X i i := by sorry
