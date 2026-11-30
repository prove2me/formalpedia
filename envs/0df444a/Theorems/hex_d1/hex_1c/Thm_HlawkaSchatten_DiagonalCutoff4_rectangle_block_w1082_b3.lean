-- Prove2me | Theorems.hex_d1.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1082_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1082_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:50:31.798234+00:00
-- url     : https://prove2.me/theorems/d11c8439-d6ab-4bd0-b621-132d12aa25f8
-- title:
--   Hlawka rectangular localization block 4 on [4137/1024,8275/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1082_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4137/1024 : ℝ) ≤ p) (hpb : p ≤ (8275/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (18538049/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14013/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5637/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(2489/4000 : ℝ) ≤ X j i ∧ X j i ≤ -(59253/100000 : ℝ) else (79623/100000 : ℝ) ≤ X j i ∧ X j i ≤ (82989/100000 : ℝ) := by sorry
