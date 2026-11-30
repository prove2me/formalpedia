-- Prove2me | Theorems.hex_56.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1124_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1124_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:09:24.243285+00:00
-- url     : https://prove2.me/theorems/5659a415-60be-418b-a416-a51038f989f7
-- title:
--   Hlawka rectangular localization block 2 on [2079/512,8317/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1124_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2079/512 : ℝ) ≤ p) (hpb : p ≤ (8317/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149122627/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16557/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2247/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11289/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14081/100000 : ℝ)*pair X i i := by sorry
