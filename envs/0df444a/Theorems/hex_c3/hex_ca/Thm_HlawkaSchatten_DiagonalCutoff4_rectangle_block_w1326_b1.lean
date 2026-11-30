-- Prove2me | Theorems.hex_c3.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1326_b1
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1326_b1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:32:59.132671+00:00
-- url     : https://prove2.me/theorems/c3caeac2-b2e9-43ef-82f7-22dad7d2994d
-- title:
--   Hlawka rectangular localization block 2 on [4285/1024,2143/512]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1326_b1 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4285/1024 : ℝ) ≤ p) (hpb : p ≤ (2143/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15409851/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16169/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (1949/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (5551/50000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (7353/50000 : ℝ)*pair X i i := by sorry
