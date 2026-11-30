-- Prove2me | Theorems.hex_b6.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1183_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1183_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:49:04.418485+00:00
-- url     : https://prove2.me/theorems/b6db1d66-7612-4608-be56-2d273d8698aa
-- title:
--   Hlawka rectangular localization block 4 on [8375/2048,1047/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1183_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8375/2048 : ℝ) ≤ p) (hpb : p ≤ (1047/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (30054859/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1759/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5703/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15559/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(5933/10000 : ℝ) else (79933/100000 : ℝ) ≤ X j i ∧ X j i ≤ (5201/6250 : ℝ) := by sorry
