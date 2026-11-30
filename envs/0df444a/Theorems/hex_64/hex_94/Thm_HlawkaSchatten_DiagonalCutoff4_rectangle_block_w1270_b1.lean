-- Prove2me | Theorems.hex_64.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1270_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1270_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:48:00.876644+00:00
-- url     : https://prove2.me/theorems/64940818-c585-4ce7-a57c-0b32c56a4569
-- title:
--   Hlawka rectangular localization block 2 on [8463/2048,529/128]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1270_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8463/2048 : ℝ) ≤ p) (hpb : p ≤ (529/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9499799/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16149/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1923/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11491/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7071/50000 : ℝ)*pair X i i := by sorry
