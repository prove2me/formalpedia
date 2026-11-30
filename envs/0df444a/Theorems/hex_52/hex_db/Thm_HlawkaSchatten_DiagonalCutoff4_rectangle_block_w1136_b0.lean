-- Prove2me | Theorems.hex_52.hex_db.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1136_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1136_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:28:28.346381+00:00
-- url     : https://prove2.me/theorems/52db726c-0f6c-4c72-93eb-e13ec8751f1a
-- title:
--   Hlawka rectangular localization block 1 on [1041/256,8329/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1136_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1041/256 : ℝ) ≤ p) (hpb : p ≤ (8329/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (74678327/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (9043/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (413/2500 : ℝ)*pair X i i := by sorry
