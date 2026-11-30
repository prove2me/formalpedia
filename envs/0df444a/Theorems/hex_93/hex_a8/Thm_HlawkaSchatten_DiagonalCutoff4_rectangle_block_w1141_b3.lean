-- Prove2me | Theorems.hex_93.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1141_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1141_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:30:53.138799+00:00
-- url     : https://prove2.me/theorems/93a806b6-6683-48e8-8447-2379971f0d09
-- title:
--   Hlawka rectangular localization block 4 on [8333/2048,4167/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1141_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8333/2048 : ℝ) ≤ p) (hpb : p ≤ (4167/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (149454197/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (439/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1419/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62231/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(29649/50000 : ℝ) else (15961/20000 : ℝ) ≤ X j i ∧ X j i ≤ (41561/50000 : ℝ) := by sorry
