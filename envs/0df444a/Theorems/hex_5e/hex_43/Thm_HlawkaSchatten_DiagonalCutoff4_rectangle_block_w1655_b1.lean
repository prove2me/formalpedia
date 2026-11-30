-- Prove2me | Theorems.hex_5e.hex_43.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1655_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1655_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:24:03.144508+00:00
-- url     : https://prove2.me/theorems/5e43687e-55a8-4800-b8ed-5b6167e93991
-- title:
--   Hlawka rectangular localization block 2 on [4935/1024,4939/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1655_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4935/1024 : ℝ) ≤ p) (hpb : p ≤ (4939/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (90088869/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16329/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1329/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(65089/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1467/2500 : ℝ) else (81287/100000 : ℝ) ≤ X j i ∧ X j i ≤ (5517/6250 : ℝ) := by sorry
