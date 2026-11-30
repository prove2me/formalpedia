-- Prove2me | Theorems.hex_96.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1354_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1354_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:58:49.205989+00:00
-- url     : https://prove2.me/theorems/964bc087-c6b4-43fc-8b41-8a00b79dfdc8
-- title:
--   Hlawka rectangular localization block 3 on [4313/1024,2157/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1354_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4313/1024 : ℝ) ≤ p) (hpb : p ≤ (2157/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (155201657/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7361/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1117/10000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(3143/5000 : ℝ) ≤ X j i ∧ X j i ≤ -(11793/20000 : ℝ) else (10003/12500 : ℝ) ≤ X j i ∧ X j i ≤ (84399/100000 : ℝ) := by sorry
