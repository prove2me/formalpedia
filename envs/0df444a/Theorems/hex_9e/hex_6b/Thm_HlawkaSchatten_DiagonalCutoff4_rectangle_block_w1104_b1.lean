-- Prove2me | Theorems.hex_9e.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1104_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1104_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:01:49.266984+00:00
-- url     : https://prove2.me/theorems/9e6bf30b-8383-46e4-a2d1-4798c5ab8b09
-- title:
--   Hlawka rectangular localization block 2 on [1037/256,8297/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1104_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1037/256 : ℝ) ≤ p) (hpb : p ≤ (8297/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (18591603/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16619/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1779/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5629/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14073/100000 : ℝ)*pair X i i := by sorry
