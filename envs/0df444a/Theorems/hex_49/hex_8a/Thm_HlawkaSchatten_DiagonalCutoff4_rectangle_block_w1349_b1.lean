-- Prove2me | Theorems.hex_49.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1349_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1349_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:57:58.98689+00:00
-- url     : https://prove2.me/theorems/498ad3ca-2fd2-4c42-b858-2899966a5b73
-- title:
--   Hlawka rectangular localization block 2 on [1077/256,4309/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1349_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1077/256 : ℝ) ≤ p) (hpb : p ≤ (4309/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4843891/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4019/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9897/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5579/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14719/100000 : ℝ)*pair X i i := by sorry
