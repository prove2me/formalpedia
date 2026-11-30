-- Prove2me | Theorems.hex_b7.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1303_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1303_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:26:56.362301+00:00
-- url     : https://prove2.me/theorems/b7375b99-edfd-41fd-96e3-a40f9ce413f1
-- title:
--   Hlawka rectangular localization block 4 on [2131/512,4263/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1303_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2131/512 : ℝ) ≤ p) (hpb : p ≤ (4263/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (76596977/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (367/2500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (691/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31421/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(29433/50000 : ℝ) else (79723/100000 : ℝ) ≤ X j i ∧ X j i ≤ (84199/100000 : ℝ) := by sorry
