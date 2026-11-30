-- Prove2me | Theorems.hex_cc.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1164_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1164_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:41:07.842821+00:00
-- url     : https://prove2.me/theorems/cca96c2e-1532-4666-a72d-11aae707c4bd
-- title:
--   Hlawka rectangular localization block 4 on [2089/512,8357/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1164_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2089/512 : ℝ) ≤ p) (hpb : p ≤ (8357/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4684473/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14061/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5691/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31117/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(14829/25000 : ℝ) else (639/800 : ℝ) ≤ X j i ∧ X j i ≤ (41587/50000 : ℝ) := by sorry
