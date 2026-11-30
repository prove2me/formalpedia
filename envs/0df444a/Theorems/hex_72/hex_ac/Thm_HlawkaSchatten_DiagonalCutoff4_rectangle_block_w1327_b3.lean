-- Prove2me | Theorems.hex_72.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1327_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1327_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:33:12.891822+00:00
-- url     : https://prove2.me/theorems/72aca28c-c5a1-4790-9d79-5c0a1e3bf108
-- title:
--   Hlawka rectangular localization block 4 on [2143/512,4287/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1327_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (2143/512 : ℝ) ≤ p) (hpb : p ≤ (4287/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (9633617/6250000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1837/12500 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (5557/50000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(1257/2000 : ℝ) ≤ X j i ∧ X j i ≤ -(1841/3125 : ℝ) else (39933/50000 : ℝ) ≤ X j i ∧ X j i ≤ (84293/100000 : ℝ) := by sorry
