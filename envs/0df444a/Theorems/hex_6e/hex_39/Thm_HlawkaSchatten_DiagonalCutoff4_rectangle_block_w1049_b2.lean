-- Prove2me | Theorems.hex_6e.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1049_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1049_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:54:09.902979+00:00
-- url     : https://prove2.me/theorems/6e3978d3-1706-4ee2-b984-f1bbbc136813
-- title:
--   Hlawka rectangular localization block 3 on [8241/2048,4121/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1049_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8241/2048 : ℝ) ≤ p) (hpb : p ≤ (4121/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147662441/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11171/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2807/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1749/12500 : ℝ)*pair X i i := by sorry
