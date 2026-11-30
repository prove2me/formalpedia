-- Prove2me | Theorems.hex_75.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1220_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1220_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:05:19.987989+00:00
-- url     : https://prove2.me/theorems/7537e32a-4871-4b78-ba09-14e6381f2d66
-- title:
--   Hlawka rectangular localization block 4 on [2103/512,8413/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1220_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2103/512 : ℝ) ≤ p) (hpb : p ≤ (8413/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (150997839/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (3523/25000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2863/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62243/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(371/625 : ℝ) else (20011/25000 : ℝ) ≤ X j i ∧ X j i ≤ (41649/50000 : ℝ) := by sorry
