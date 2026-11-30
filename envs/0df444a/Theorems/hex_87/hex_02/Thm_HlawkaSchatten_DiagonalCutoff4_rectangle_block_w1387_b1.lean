-- Prove2me | Theorems.hex_87.hex_02.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1387_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1387_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:14:53.173963+00:00
-- url     : https://prove2.me/theorems/8702f666-456f-4705-b37f-0a3c6a075b58
-- title:
--   Hlawka rectangular localization block 2 on [2173/512,4347/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1387_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2173/512 : ℝ) ≤ p) (hpb : p ≤ (4347/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (156504483/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15937/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2533/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5623/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (737/5000 : ℝ)*pair X i i := by sorry
