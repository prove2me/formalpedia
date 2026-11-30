-- Prove2me | Theorems.hex_4f.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1376_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1376_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:11:47.305748+00:00
-- url     : https://prove2.me/theorems/4fd49c97-e655-416c-aa56-8e5d0acf8ed2
-- title:
--   Hlawka rectangular localization block 4 on [4335/1024,271/64]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1376_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4335/1024 : ℝ) ≤ p) (hpb : p ≤ (271/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (609648/390625 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14727/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2807/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(6287/10000 : ℝ) ≤ X j i ∧ X j i ≤ -(1844/3125 : ℝ) else (80151/100000 : ℝ) ≤ X j i ∧ X j i ≤ (21121/25000 : ℝ) := by sorry
