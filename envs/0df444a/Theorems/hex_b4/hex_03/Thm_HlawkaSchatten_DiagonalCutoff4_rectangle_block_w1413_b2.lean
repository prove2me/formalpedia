-- Prove2me | Theorems.hex_b4.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1413_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1413_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:32:14.523331+00:00
-- url     : https://prove2.me/theorems/b4034de4-92ec-4db3-891c-bbfac1710596
-- title:
--   Hlawka rectangular localization block 3 on [1093/256,4373/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1413_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (1093/256 : ℝ) ≤ p) (hpb : p ≤ (4373/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (31506591/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14753/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11303/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(6289/10000 : ℝ) ≤ X j i ∧ X j i ≤ -(59081/100000 : ℝ) else (2009/2500 : ℝ) ≤ X j i ∧ X j i ≤ (677/800 : ℝ) := by sorry
