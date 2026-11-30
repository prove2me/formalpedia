-- Prove2me | Theorems.hex_bb.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1445_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1445_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:37:47.068983+00:00
-- url     : https://prove2.me/theorems/bbb9ef85-44f0-4929-af5f-8b18ce2e0048
-- title:
--   Hlawka rectangular localization block 1 on [1101/256,4405/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1445_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1101/256 : ℝ) ≤ p) (hpb : p ≤ (4405/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (79400569/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10451/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1969/12500 : ℝ)*pair X i i := by sorry
