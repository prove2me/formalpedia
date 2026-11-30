-- Prove2me | Theorems.hex_5e.hex_4e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1085_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1085_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:54:37.914853+00:00
-- url     : https://prove2.me/theorems/5e4eec5e-b6f9-4337-9290-e6aee39bbac0
-- title:
--   Hlawka rectangular localization block 4 on [8277/2048,4139/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1085_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8277/2048 : ℝ) ≤ p) (hpb : p ≤ (4139/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148362793/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2803/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5639/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31113/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(11851/20000 : ℝ) else (4977/6250 : ℝ) ≤ X j i ∧ X j i ≤ (20749/25000 : ℝ) := by sorry
