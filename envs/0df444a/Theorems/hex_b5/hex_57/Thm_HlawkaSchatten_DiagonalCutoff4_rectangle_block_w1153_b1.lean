-- Prove2me | Theorems.hex_b5.hex_57.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1153_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1153_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:36:19.816587+00:00
-- url     : https://prove2.me/theorems/b557a5f1-999e-4808-8a30-a5b0140abc91
-- title:
--   Hlawka rectangular localization block 2 on [8345/2048,4173/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1153_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8345/2048 : ℝ) ≤ p) (hpb : p ≤ (4173/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149688377/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1647/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (57/625 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11331/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14093/100000 : ℝ)*pair X i i := by sorry
