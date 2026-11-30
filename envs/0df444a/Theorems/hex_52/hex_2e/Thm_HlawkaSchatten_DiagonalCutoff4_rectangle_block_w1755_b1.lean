-- Prove2me | Theorems.hex_52.hex_2e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1755_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1755_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T01:01:22.376401+00:00
-- url     : https://prove2.me/theorems/522e83ca-d134-4e05-a455-da00b3faf0df
-- title:
--   Hlawka rectangular localization block 2 on [5839/1024,5855/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1755_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5839/1024 : ℝ) ≤ p) (hpb : p ≤ (5855/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (108817427/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17879/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (91/1000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(69009/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(29179/50000 : ℝ) else (20463/25000 : ℝ) ≤ X j i ∧ X j i ≤ (92991/100000 : ℝ) := by sorry
