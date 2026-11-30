-- Prove2me | Theorems.hex_ce.hex_5f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1316_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1316_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:29:43.08199+00:00
-- url     : https://prove2.me/theorems/ce5f5fa3-1fa7-4e0f-b31b-04e8e7657683
-- title:
--   Hlawka rectangular localization block 2 on [4275/1024,1069/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1316_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4275/1024 : ℝ) ≤ p) (hpb : p ≤ (1069/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (76852523/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16211/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2419/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11077/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14701/100000 : ℝ)*pair X i i := by sorry
