-- Prove2me | Theorems.hex_57.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1104_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1104_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:01:55.451661+00:00
-- url     : https://prove2.me/theorems/57c9f229-e38a-42b6-8418-b472fe7efb77
-- title:
--   Hlawka rectangular localization block 4 on [1037/256,8297/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1104_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1037/256 : ℝ) ≤ p) (hpb : p ≤ (8297/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (18591603/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7013/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11303/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62227/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59269/100000 : ℝ) else (79691/100000 : ℝ) ≤ X j i ∧ X j i ≤ (83039/100000 : ℝ) := by sorry
