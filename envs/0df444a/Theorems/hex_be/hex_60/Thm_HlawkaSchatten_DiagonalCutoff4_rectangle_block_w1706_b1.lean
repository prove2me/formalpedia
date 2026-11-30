-- Prove2me | Theorems.hex_be.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1706_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1706_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:44:52.991619+00:00
-- url     : https://prove2.me/theorems/be603b95-14a7-4096-a78c-4ac6f4ed5548
-- title:
--   Hlawka rectangular localization block 2 on [5263/1024,5271/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1706_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5263/1024 : ℝ) ≤ p) (hpb : p ≤ (5271/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (96819777/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8567/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4983/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(6671/10000 : ℝ) ≤ X j i ∧ X j i ≤ -(58309/100000 : ℝ) else (81351/100000 : ℝ) ≤ X j i ∧ X j i ≤ (45183/50000 : ℝ) := by sorry
