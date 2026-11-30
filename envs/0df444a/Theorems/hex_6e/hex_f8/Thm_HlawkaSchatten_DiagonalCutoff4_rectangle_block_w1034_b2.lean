-- Prove2me | Theorems.hex_6e.hex_f8.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1034_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1034_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:41:23.592443+00:00
-- url     : https://prove2.me/theorems/6ef87d79-6a9d-455f-80d0-a0c3a9f80ec6
-- title:
--   Hlawka rectangular localization block 3 on [4113/1024,8227/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1034_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4113/1024 : ℝ) ≤ p) (hpb : p ≤ (8227/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (36842731/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7023/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5573/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11207/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (13983/100000 : ℝ)*pair X i i := by sorry
