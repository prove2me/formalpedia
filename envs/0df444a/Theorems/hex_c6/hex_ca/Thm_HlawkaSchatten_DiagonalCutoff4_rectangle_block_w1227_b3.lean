-- Prove2me | Theorems.hex_c6.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1227_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1227_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:07:44.152114+00:00
-- url     : https://prove2.me/theorems/c6ca8a37-8cb2-4e57-8612-334ab8873e16
-- title:
--   Hlawka rectangular localization block 4 on [8419/2048,2105/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1227_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8419/2048 : ℝ) ≤ p) (hpb : p ≤ (2105/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (75567419/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (881/6250 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11461/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15561/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(11873/20000 : ℝ) else (2502/3125 : ℝ) ≤ X j i ∧ X j i ≤ (83313/100000 : ℝ) := by sorry
