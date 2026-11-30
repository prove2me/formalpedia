-- Prove2me | Theorems.hex_88.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1457_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1457_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:43:59.917223+00:00
-- url     : https://prove2.me/theorems/888e2c6a-cdd8-447b-959b-b8046543efb2
-- title:
--   Hlawka rectangular localization block 3 on [69/16,4417/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1457_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (4417/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15927737/10000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7387/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11393/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11397/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (1477/10000 : ℝ)*pair X i i := by sorry
