-- Prove2me | Theorems.hex_d1.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1504_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1504_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:02:46.608584+00:00
-- url     : https://prove2.me/theorems/d12f64c6-1a69-4f9a-b7fb-6e781ebb15eb
-- title:
--   Hlawka rectangular localization block 2 on [4503/1024,4505/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1504_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4503/1024 : ℝ) ≤ p) (hpb : p ≤ (4505/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (20342551/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16027/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5191/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2721/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7741/50000 : ℝ)*pair X i i := by sorry
