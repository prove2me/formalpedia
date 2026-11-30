-- Prove2me | Theorems.hex_67.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1148_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1148_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:33:33.418654+00:00
-- url     : https://prove2.me/theorems/679e63a0-c499-4b3f-83d8-e8122b612b94
-- title:
--   Hlawka rectangular localization block 4 on [2085/512,8341/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1148_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2085/512 : ℝ) ≤ p) (hpb : p ≤ (8341/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149590789/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5681/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(7779/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(59303/100000 : ℝ) else (79827/100000 : ℝ) ≤ X j i ∧ X j i ≤ (41569/50000 : ℝ) := by sorry
