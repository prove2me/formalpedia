-- Prove2me | Theorems.hex_6e.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1360_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1360_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:00:56.824391+00:00
-- url     : https://prove2.me/theorems/6e90432c-5fac-4290-9823-c751ce8247fb
-- title:
--   Hlawka rectangular localization block 4 on [4319/1024,135/32]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1360_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4319/1024 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (1942979/1250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14717/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11191/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62863/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1843/3125 : ℝ) else (80059/100000 : ℝ) ≤ X j i ∧ X j i ≤ (42211/50000 : ℝ) := by sorry
