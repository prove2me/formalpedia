-- Prove2me | Theorems.hex_86.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1671_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1671_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:31:40.526924+00:00
-- url     : https://prove2.me/theorems/86b5eb9d-fe54-412d-b1ec-42faddb4398f
-- title:
--   Hlawka rectangular localization block 2 on [4999/1024,5003/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1671_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4999/1024 : ℝ) ≤ p) (hpb : p ≤ (5003/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (36558193/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (407/2500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (429/4000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1629/2500 : ℝ) ≤ X j i ∧ X j i ≤ -(14713/25000 : ℝ) else (8157/10000 : ℝ) ≤ X j i ∧ X j i ≤ (11053/12500 : ℝ) := by sorry
