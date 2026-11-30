-- Prove2me | Theorems.hex_a0.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1489_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1489_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:51:00.739691+00:00
-- url     : https://prove2.me/theorems/a0c91e37-a98a-418d-b163-599f23492882
-- title:
--   Hlawka rectangular localization block 3 on [4473/1024,4475/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1489_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4473/1024 : ℝ) ≤ p) (hpb : p ≤ (4475/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (161544171/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15479/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10823/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1991/3125 : ℝ) ≤ X j i ∧ X j i ≤ -(1463/2500 : ℝ) else (20017/25000 : ℝ) ≤ X j i ∧ X j i ≤ (85853/100000 : ℝ) := by sorry
