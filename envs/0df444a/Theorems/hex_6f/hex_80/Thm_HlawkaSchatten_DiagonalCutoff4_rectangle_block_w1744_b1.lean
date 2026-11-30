-- Prove2me | Theorems.hex_6f.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1744_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1744_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:56:34.83883+00:00
-- url     : https://prove2.me/theorems/6f80fe53-d7e2-4dab-8d3d-7e1dbea99279
-- title:
--   Hlawka rectangular localization block 2 on [5663/1024,5679/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1744_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (5663/1024 : ℝ) ≤ p) (hpb : p ≤ (5679/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (105130561/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (9047/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (4479/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(34401/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(57813/100000 : ℝ) else (8121/10000 : ℝ) ≤ X j i ∧ X j i ≤ (46393/50000 : ℝ) := by sorry
