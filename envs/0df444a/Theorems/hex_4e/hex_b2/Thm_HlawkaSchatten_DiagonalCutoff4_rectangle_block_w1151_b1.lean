-- Prove2me | Theorems.hex_4e.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1151_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1151_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:34:40.374597+00:00
-- url     : https://prove2.me/theorems/4eb2e9ce-2ded-4f58-8a1f-e08f3507c8e5
-- title:
--   Hlawka rectangular localization block 2 on [8343/2048,1043/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1151_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8343/2048 : ℝ) ≤ p) (hpb : p ≤ (1043/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7482467/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (4119/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9111/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (354/3125 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14093/100000 : ℝ)*pair X i i := by sorry
