-- Prove2me | Theorems.hex_cb.hex_6d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1499_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1499_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:02:26.092953+00:00
-- url     : https://prove2.me/theorems/cb6d75ca-1aa1-4872-aff8-0ccfcd4bcf82
-- title:
--   Hlawka rectangular localization block 3 on [4493/1024,4495/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1499_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4493/1024 : ℝ) ≤ p) (hpb : p ≤ (4495/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (40585357/25000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (15481/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (679/6250 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(63723/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(58567/100000 : ℝ) else (40089/50000 : ℝ) ≤ X j i ∧ X j i ≤ (42959/50000 : ℝ) := by sorry
