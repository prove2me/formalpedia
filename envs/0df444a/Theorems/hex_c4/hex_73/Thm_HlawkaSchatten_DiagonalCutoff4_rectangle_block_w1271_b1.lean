-- Prove2me | Theorems.hex_c4.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1271_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1271_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:48:31.476082+00:00
-- url     : https://prove2.me/theorems/c473a33c-b9d4-43ae-ab7d-bf01a7cf2a13
-- title:
--   Hlawka rectangular localization block 2 on [529/128,8465/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1271_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (529/128 : ℝ) ≤ p) (hpb : p ≤ (8465/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152016389/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8073/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9619/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11493/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14143/100000 : ℝ)*pair X i i := by sorry
