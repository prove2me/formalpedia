-- Prove2me | Theorems.hex_4b.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1541_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1541_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:11:59.489139+00:00
-- url     : https://prove2.me/theorems/4b872b26-7f15-4c6e-a930-c041ef83f022
-- title:
--   Hlawka rectangular localization block 2 on [4577/1024,4579/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1541_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4577/1024 : ℝ) ≤ p) (hpb : p ≤ (4579/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (165699971/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1987/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2129/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11023/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i := by sorry
