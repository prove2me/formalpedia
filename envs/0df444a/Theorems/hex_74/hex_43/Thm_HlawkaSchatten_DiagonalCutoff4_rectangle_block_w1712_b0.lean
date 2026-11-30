-- Prove2me | Theorems.hex_74.hex_43.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1712_b0
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1712_b0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:46:30.343884+00:00
-- url     : https://prove2.me/theorems/744306d9-8817-4601-8783-eaadb8d477f6
-- title:
--   Hlawka rectangular localization block 1 on [5311/1024,5319/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1712_b0 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5311/1024 : ℝ) ≤ p) (hpb : p ≤ (5319/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (24452893/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (0 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10017/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (17089/100000 : ℝ)*pair X i i := by sorry
