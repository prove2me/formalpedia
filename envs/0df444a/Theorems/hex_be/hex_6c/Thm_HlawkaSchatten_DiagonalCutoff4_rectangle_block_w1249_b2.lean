-- Prove2me | Theorems.hex_be.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1249_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1249_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:15:40.288702+00:00
-- url     : https://prove2.me/theorems/be6c0f30-db3a-465f-8aef-56cebf7372e0
-- title:
--   Hlawka rectangular localization block 3 on [8441/2048,4221/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1249_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8441/2048 : ℝ) ≤ p) (hpb : p ≤ (4221/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151565637/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14133/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11463/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(7781/12500 : ℝ) ≤ X j i ∧ X j i ≤ -(59383/100000 : ℝ) else (80129/100000 : ℝ) ≤ X j i ∧ X j i ≤ (83361/100000 : ℝ) := by sorry
