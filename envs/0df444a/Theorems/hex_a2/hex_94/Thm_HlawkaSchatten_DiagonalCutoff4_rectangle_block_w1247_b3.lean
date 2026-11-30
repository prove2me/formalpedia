-- Prove2me | Theorems.hex_a2.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1247_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1247_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:15:24.280497+00:00
-- url     : https://prove2.me/theorems/a294c7c3-6980-4b06-82a3-672c5ea8f271
-- title:
--   Hlawka rectangular localization block 4 on [8439/2048,1055/256]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1247_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8439/2048 : ℝ) ≤ p) (hpb : p ≤ (1055/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151526459/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14107/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2297/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(7781/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(59381/100000 : ℝ) else (20031/25000 : ℝ) ≤ X j i ∧ X j i ≤ (83357/100000 : ℝ) := by sorry
