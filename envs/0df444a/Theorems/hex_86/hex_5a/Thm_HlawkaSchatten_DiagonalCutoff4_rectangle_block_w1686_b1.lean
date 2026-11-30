-- Prove2me | Theorems.hex_86.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1686_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1686_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:35:30.739994+00:00
-- url     : https://prove2.me/theorems/865a1f7d-f4e8-47ea-b28d-5345535e052e
-- title:
--   Hlawka rectangular localization block 2 on [5103/1024,5111/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1686_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5103/1024 : ℝ) ≤ p) (hpb : p ≤ (5111/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (11690731/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1729/10000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9767/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(66541/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(11567/20000 : ℝ) else (80663/100000 : ℝ) ≤ X j i ∧ X j i ≤ (11259/12500 : ℝ) := by sorry
