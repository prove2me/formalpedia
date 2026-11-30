-- Prove2me | Theorems.hex_9f.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1116_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1116_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:06:59.140204+00:00
-- url     : https://prove2.me/theorems/9f717c0a-11ea-49f7-ae85-047aef63d05a
-- title:
--   Hlawka rectangular localization block 1 on [2077/512,8309/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1116_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2077/512 : ℝ) ≤ p) (hpb : p ≤ (8309/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14896667/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (8951/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (16581/100000 : ℝ)*pair X i i := by sorry
