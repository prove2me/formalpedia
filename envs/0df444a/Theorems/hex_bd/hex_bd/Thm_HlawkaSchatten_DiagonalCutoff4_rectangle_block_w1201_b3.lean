-- Prove2me | Theorems.hex_bd.hex_bd.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1201_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1201_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:58:51.1079+00:00
-- url     : https://prove2.me/theorems/bdbd4cac-05f7-48d6-a6fe-247d15c8ef9e
-- title:
--   Hlawka rectangular localization block 4 on [8393/2048,4197/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1201_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8393/2048 : ℝ) ≤ p) (hpb : p ≤ (4197/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (37656541/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7041/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11429/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62239/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(11869/20000 : ℝ) else (79987/100000 : ℝ) ≤ X j i ∧ X j i ≤ (10407/12500 : ℝ) := by sorry
