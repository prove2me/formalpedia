-- Prove2me | Theorems.hex_8b.hex_17.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1587_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1587_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:51:12.64475+00:00
-- url     : https://prove2.me/theorems/8b17d054-dff7-4073-8267-b0a5c1d2ace7
-- title:
--   Hlawka rectangular localization block 2 on [4669/1024,4671/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1587_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4669/1024 : ℝ) ≤ p) (hpb : p ≤ (4671/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (169396193/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15769/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10911/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (447/4000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (15483/100000 : ℝ)*pair X i i := by sorry
