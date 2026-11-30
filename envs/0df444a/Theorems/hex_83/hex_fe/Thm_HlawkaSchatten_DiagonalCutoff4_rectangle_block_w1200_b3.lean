-- Prove2me | Theorems.hex_83.hex_fe.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1200_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1200_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:58:21.415974+00:00
-- url     : https://prove2.me/theorems/83fe21b1-6a8c-40d4-964d-893098b4a5da
-- title:
--   Hlawka rectangular localization block 4 on [1049/256,8393/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1200_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1049/256 : ℝ) ≤ p) (hpb : p ≤ (8393/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15060661/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2857/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62239/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(3709/6250 : ℝ) else (4999/6250 : ℝ) ≤ X j i ∧ X j i ≤ (83253/100000 : ℝ) := by sorry
