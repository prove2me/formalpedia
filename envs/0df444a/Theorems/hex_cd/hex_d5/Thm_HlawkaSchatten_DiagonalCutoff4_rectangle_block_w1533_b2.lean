-- Prove2me | Theorems.hex_cd.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1533_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1533_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:10:55.056062+00:00
-- url     : https://prove2.me/theorems/cdd54f58-2531-4121-9523-64fe41495d37
-- title:
--   Hlawka rectangular localization block 3 on [4561/1024,4563/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1533_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4561/1024 : ℝ) ≤ p) (hpb : p ≤ (4563/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (165059021/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3097/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5497/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63769/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58727/100000 : ℝ) else (40271/50000 : ℝ) ≤ X j i ∧ X j i ≤ (10767/12500 : ℝ) := by sorry
