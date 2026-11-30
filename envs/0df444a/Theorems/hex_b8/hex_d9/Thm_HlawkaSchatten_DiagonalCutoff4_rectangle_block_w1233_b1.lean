-- Prove2me | Theorems.hex_b8.hex_d9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1233_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1233_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:09:57.818908+00:00
-- url     : https://prove2.me/theorems/b8d9b0c7-f41b-44bb-8706-9bd572bf1b37
-- title:
--   Hlawka rectangular localization block 2 on [8425/2048,4213/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1233_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8425/2048 : ℝ) ≤ p) (hpb : p ≤ (4213/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75626147/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16247/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9463/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5721/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7063/50000 : ℝ)*pair X i i := by sorry
