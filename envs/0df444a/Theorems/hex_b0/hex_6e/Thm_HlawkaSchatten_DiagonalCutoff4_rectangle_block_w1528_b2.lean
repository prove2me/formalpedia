-- Prove2me | Theorems.hex_b0.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1528_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1528_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:10:01.506218+00:00
-- url     : https://prove2.me/theorems/b06e0fde-e438-4f3b-af15-096cf0afda2b
-- title:
--   Hlawka rectangular localization block 3 on [4551/1024,4553/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1528_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4551/1024 : ℝ) ≤ p) (hpb : p ≤ (4553/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (41164679/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3871/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (343/3125 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63761/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58703/100000 : ℝ) else (80489/100000 : ℝ) ≤ X j i ∧ X j i ≤ (10763/12500 : ℝ) := by sorry
