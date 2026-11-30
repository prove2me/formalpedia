-- Prove2me | Theorems.hex_c2.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1050_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1050_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:54:16.067882+00:00
-- url     : https://prove2.me/theorems/c2bf3c34-4756-4f2e-aa41-e81fc4aed009
-- title:
--   Hlawka rectangular localization block 2 on [4121/1024,8243/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1050_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4121/1024 : ℝ) ≤ p) (hpb : p ≤ (8243/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73840941/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8397/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1079/12500 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2793/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3513/25000 : ℝ)*pair X i i := by sorry
