-- Prove2me | Theorems.hex_cc.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1691_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1691_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:39:04.600355+00:00
-- url     : https://prove2.me/theorems/ccd40725-c97a-4d3c-a3ec-805a0cf76b03
-- title:
--   Hlawka rectangular localization block 2 on [5143/1024,5151/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1691_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5143/1024 : ℝ) ≤ p) (hpb : p ≤ (5151/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (94347533/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (69/400 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4911/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(66581/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(28977/50000 : ℝ) else (2021/2500 : ℝ) ≤ X j i ∧ X j i ≤ (90147/100000 : ℝ) := by sorry
