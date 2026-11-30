-- Prove2me | Theorems.hex_d5.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1204_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1204_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:59:37.163048+00:00
-- url     : https://prove2.me/theorems/d5c4abe3-14ae-4e98-bea6-02334f4c564c
-- title:
--   Hlawka rectangular localization block 2 on [2099/512,8397/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1204_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2099/512 : ℝ) ≤ p) (hpb : p ≤ (8397/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4708901/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (653/4000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4671/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11403/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7057/50000 : ℝ)*pair X i i := by sorry
