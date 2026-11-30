-- Prove2me | Theorems.hex_61.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1417_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1417_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:33:17.352374+00:00
-- url     : https://prove2.me/theorems/616a7e48-3abc-4367-834e-aa39104d27dd
-- title:
--   Hlawka rectangular localization block 3 on [547/128,4377/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1417_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (547/128 : ℝ) ≤ p) (hpb : p ≤ (4377/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (19711417/12500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2951/20000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11311/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15723/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59089/100000 : ℝ) else (40191/50000 : ℝ) ≤ X j i ∧ X j i ≤ (529/625 : ℝ) := by sorry
