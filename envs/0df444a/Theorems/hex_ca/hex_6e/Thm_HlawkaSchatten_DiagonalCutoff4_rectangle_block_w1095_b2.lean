-- Prove2me | Theorems.hex_ca.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1095_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1095_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:58:04.50658+00:00
-- url     : https://prove2.me/theorems/ca6e71a0-0a44-4d68-be4d-a17d4f17f43e
-- title:
--   Hlawka rectangular localization block 3 on [8287/2048,259/64]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1095_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8287/2048 : ℝ) ≤ p) (hpb : p ≤ (259/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (18569689/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1407/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2811/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11291/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14021/100000 : ℝ)*pair X i i := by sorry
