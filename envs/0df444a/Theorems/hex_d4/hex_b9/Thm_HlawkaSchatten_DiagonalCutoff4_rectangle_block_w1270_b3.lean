-- Prove2me | Theorems.hex_d4.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1270_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1270_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:47:52.377222+00:00
-- url     : https://prove2.me/theorems/d4b9e28b-7ffd-4b5f-9dee-e79cb811f78d
-- title:
--   Hlawka rectangular localization block 4 on [8463/2048,529/128]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1270_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8463/2048 : ℝ) ≤ p) (hpb : p ≤ (529/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9499799/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14119/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11513/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15563/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59401/100000 : ℝ) else (40097/50000 : ℝ) ≤ X j i ∧ X j i ≤ (83409/100000 : ℝ) := by sorry
