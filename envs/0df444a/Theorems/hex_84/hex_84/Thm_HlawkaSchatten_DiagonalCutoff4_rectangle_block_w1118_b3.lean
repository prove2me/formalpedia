-- Prove2me | Theorems.hex_84.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1118_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1118_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:07:17.521239+00:00
-- url     : https://prove2.me/theorems/8484450e-b29b-4ba6-a08a-a0a61dae8511
-- title:
--   Hlawka rectangular localization block 4 on [4155/1024,8311/2048]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1118_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4155/1024 : ℝ) ≤ p) (hpb : p ≤ (8311/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29801131/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (7017/50000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5661/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(15557/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(741/1250 : ℝ) else (15947/20000 : ℝ) ≤ X j i ∧ X j i ≤ (8307/10000 : ℝ) := by sorry
