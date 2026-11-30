-- Prove2me | Theorems.hex_ba.hex_aa.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1675_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1675_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:32:32.508382+00:00
-- url     : https://prove2.me/theorems/baaa91c8-7290-4073-901c-e414034b0b8e
-- title:
--   Hlawka rectangular localization block 2 on [5015/1024,5023/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1675_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5015/1024 : ℝ) ≤ p) (hpb : p ≤ (5023/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (183445147/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17379/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1927/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(66461/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(57571/100000 : ℝ) else (40129/50000 : ℝ) ≤ X j i ∧ X j i ≤ (17981/20000 : ℝ) := by sorry
