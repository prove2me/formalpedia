-- Prove2me | Theorems.hex_97.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1266_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1266_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:47:37.415222+00:00
-- url     : https://prove2.me/theorems/97f23e72-3e40-4d9f-9c1d-569d8b7c12ed
-- title:
--   Hlawka rectangular localization block 3 on [4229/1024,8459/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1266_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4229/1024 : ℝ) ≤ p) (hpb : p ≤ (8459/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (30379753/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (707/5000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2297/20000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (2877/25000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (3529/25000 : ℝ)*pair X i i := by sorry
