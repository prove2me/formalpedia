-- Prove2me | Theorems.hex_9f.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1123_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1123_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:09:13.180542+00:00
-- url     : https://prove2.me/theorems/9f3f7c8c-4851-4d5d-ad02-bd5d65512803
-- title:
--   Hlawka rectangular localization block 3 on [8315/2048,2079/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1123_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8315/2048 : ℝ) ≤ p) (hpb : p ≤ (2079/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (14910313/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11287/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11329/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14037/100000 : ℝ)*pair X i i := by sorry
