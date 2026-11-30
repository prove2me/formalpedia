-- Prove2me | Theorems.hex_a5.hex_3c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1317_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1317_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:30:47.309858+00:00
-- url     : https://prove2.me/theorems/a53cd604-b03b-464f-9af0-831ece74937e
-- title:
--   Hlawka rectangular localization block 3 on [1069/256,4277/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1317_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1069/256 : ℝ) ≤ p) (hpb : p ≤ (4277/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (7687219/5000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14701/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11079/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31423/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(58893/100000 : ℝ) else (79807/100000 : ℝ) ≤ X j i ∧ X j i ≤ (42127/50000 : ℝ) := by sorry
