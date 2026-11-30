-- Prove2me | Theorems.hex_63.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1743_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1743_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:56:33.824166+00:00
-- url     : https://prove2.me/theorems/63c9ba28-dec6-4731-b17f-2f7ea0566a11
-- title:
--   Hlawka rectangular localization block 2 on [5647/1024,5663/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1743_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5647/1024 : ℝ) ≤ p) (hpb : p ≤ (5663/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (52398121/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9057/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8943/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(4299/6250 : ℝ) ≤ X j i ∧ X j i ≤ -(57763/100000 : ℝ) else (1623/2000 : ℝ) ≤ X j i ∧ X j i ≤ (92767/100000 : ℝ) := by sorry
