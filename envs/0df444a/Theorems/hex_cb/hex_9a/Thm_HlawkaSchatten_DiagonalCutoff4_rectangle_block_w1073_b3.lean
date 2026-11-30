-- Prove2me | Theorems.hex_cb.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1073_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1073_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:12:17.872337+00:00
-- url     : https://prove2.me/theorems/cb9a3918-c6cb-42d0-a7c3-af57d6808b35
-- title:
--   Hlawka rectangular localization block 4 on [8265/2048,4133/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1073_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8265/2048 : ℝ) ≤ p) (hpb : p ≤ (4133/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148129231/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14007/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11261/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(2489/4000 : ℝ) ≤ X j i ∧ X j i ≤ -(29623/50000 : ℝ) else (39797/50000 : ℝ) ≤ X j i ∧ X j i ≤ (10371/12500 : ℝ) := by sorry
