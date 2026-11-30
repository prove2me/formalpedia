-- Prove2me | Theorems.hex_6b.hex_fd.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1081_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1081_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:49:51.95879+00:00
-- url     : https://prove2.me/theorems/6bfd2ce4-7cfa-4322-ab67-e9e183b9067e
-- title:
--   Hlawka rectangular localization block 3 on [8273/2048,4137/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1081_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8273/2048 : ℝ) ≤ p) (hpb : p ≤ (4137/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148284927/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (879/6250 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5611/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (1409/12500 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3503/25000 : ℝ)*pair X i i := by sorry
