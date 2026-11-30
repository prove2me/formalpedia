-- Prove2me | Theorems.hex_78.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1044_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1044_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:49:41.772214+00:00
-- url     : https://prove2.me/theorems/78b934f2-fea4-40db-b85e-995fc1f5cc66
-- title:
--   Hlawka rectangular localization block 4 on [2059/512,8237/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1044_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2059/512 : ℝ) ≤ p) (hpb : p ≤ (8237/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (147565249/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13989/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11221/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3889/6250 : ℝ) ≤ X j i ∧ X j i ≤ -(7403/12500 : ℝ) else (79503/100000 : ℝ) ≤ X j i ∧ X j i ≤ (41451/50000 : ℝ) := by sorry
