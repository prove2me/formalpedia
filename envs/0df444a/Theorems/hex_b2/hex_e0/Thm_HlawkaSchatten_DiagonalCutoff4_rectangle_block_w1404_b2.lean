-- Prove2me | Theorems.hex_b2.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1404_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1404_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:30:42.327008+00:00
-- url     : https://prove2.me/theorems/b2e0ef4d-e23c-482a-b6d1-ebe99c6eba7b
-- title:
--   Hlawka rectangular localization block 3 on [4363/1024,1091/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1404_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4363/1024 : ℝ) ≤ p) (hpb : p ≤ (1091/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (39294187/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14749/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11283/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12577/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(59063/100000 : ℝ) else (8031/10000 : ℝ) ≤ X j i ∧ X j i ≤ (84591/100000 : ℝ) := by sorry
