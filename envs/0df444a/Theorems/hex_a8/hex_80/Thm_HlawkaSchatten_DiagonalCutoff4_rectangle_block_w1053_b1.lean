-- Prove2me | Theorems.hex_a8.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1053_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1053_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:56:51.199679+00:00
-- url     : https://prove2.me/theorems/a8809737-e24a-438b-8da7-3a36ad189c73
-- title:
--   Hlawka rectangular localization block 2 on [8245/2048,4123/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1053_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8245/2048 : ℝ) ≤ p) (hpb : p ≤ (4123/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147740209/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1049/6250 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1081/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11177/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14053/100000 : ℝ)*pair X i i := by sorry
