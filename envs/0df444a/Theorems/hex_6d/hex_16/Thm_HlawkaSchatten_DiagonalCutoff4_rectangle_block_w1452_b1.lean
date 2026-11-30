-- Prove2me | Theorems.hex_6d.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1452_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1452_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:38:43.890754+00:00
-- url     : https://prove2.me/theorems/6d16ac2b-8aa4-42b1-8b6e-483ae48c94a7
-- title:
--   Hlawka rectangular localization block 2 on [4411/1024,1103/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1452_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4411/1024 : ℝ) ≤ p) (hpb : p ≤ (1103/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9942431/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3933/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10487/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11383/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3693/25000 : ℝ)*pair X i i := by sorry
