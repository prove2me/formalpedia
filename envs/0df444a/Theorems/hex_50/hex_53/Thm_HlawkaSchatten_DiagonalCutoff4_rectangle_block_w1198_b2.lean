-- Prove2me | Theorems.hex_50.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1198_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1198_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:57:03.106152+00:00
-- url     : https://prove2.me/theorems/505358b0-df77-4e9e-8c77-9610d282afb8
-- title:
--   Hlawka rectangular localization block 3 on [4195/1024,8391/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1198_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4195/1024 : ℝ) ≤ p) (hpb : p ≤ (8391/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150567503/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (441/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2279/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (457/4000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (88/625 : ℝ)*pair X i i := by sorry
