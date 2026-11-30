-- Prove2me | Theorems.hex_84.hex_00.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1216_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1216_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:03:54.271665+00:00
-- url     : https://prove2.me/theorems/8400215d-c033-44a0-9713-7c444588ce15
-- title:
--   Hlawka rectangular localization block 2 on [1051/256,8409/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1216_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1051/256 : ℝ) ≤ p) (hpb : p ≤ (8409/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15091957/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4073/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (587/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11419/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14119/100000 : ℝ)*pair X i i := by sorry
