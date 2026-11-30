-- Prove2me | Theorems.hex_6e.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1192_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1192_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:55:12.871036+00:00
-- url     : https://prove2.me/theorems/6e6c4013-91ee-4eab-a949-7407302f60cd
-- title:
--   Hlawka rectangular localization block 4 on [131/32,8385/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1192_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (8385/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (752251/500000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14077/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5709/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31119/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(59337/100000 : ℝ) else (1999/2500 : ℝ) ≤ X j i ∧ X j i ≤ (20809/25000 : ℝ) := by sorry
