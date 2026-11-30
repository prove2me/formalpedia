-- Prove2me | Theorems.hex_60.hex_f9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1102_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1102_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:00:35.110993+00:00
-- url     : https://prove2.me/theorems/60f91aa9-c05f-4198-8b7d-25db65db376a
-- title:
--   Hlawka rectangular localization block 3 on [4147/1024,8295/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1102_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4147/1024 : ℝ) ≤ p) (hpb : p ≤ (8295/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148693861/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14073/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2251/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11301/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (561/4000 : ℝ)*pair X i i := by sorry
