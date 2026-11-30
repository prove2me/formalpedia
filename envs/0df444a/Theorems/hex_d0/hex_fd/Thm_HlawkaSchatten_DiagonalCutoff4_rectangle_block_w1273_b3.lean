-- Prove2me | Theorems.hex_d0.hex_fd.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1273_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1273_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:49:40.498843+00:00
-- url     : https://prove2.me/theorems/d0fdc887-9609-459a-a527-44b9ac5213d5
-- title:
--   Hlawka rectangular localization block 4 on [4233/1024,8467/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1273_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4233/1024 : ℝ) ≤ p) (hpb : p ≤ (8467/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (152055603/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14121/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11517/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62253/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(59403/100000 : ℝ) else (80203/100000 : ℝ) ≤ X j i ∧ X j i ≤ (16683/20000 : ℝ) := by sorry
