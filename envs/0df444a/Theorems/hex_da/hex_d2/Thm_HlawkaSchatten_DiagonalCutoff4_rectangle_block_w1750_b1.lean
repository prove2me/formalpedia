-- Prove2me | Theorems.hex_da.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1750_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1750_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:58:53.452609+00:00
-- url     : https://prove2.me/theorems/dad25780-1247-445b-bd25-882b9c36eae0
-- title:
--   Hlawka rectangular localization block 2 on [5759/1024,5775/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1750_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5759/1024 : ℝ) ≤ p) (hpb : p ≤ (5775/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (214278987/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2247/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (9039/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(68913/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(1816/3125 : ℝ) else (40783/50000 : ℝ) ≤ X j i ∧ X j i ≤ (92899/100000 : ℝ) := by sorry
