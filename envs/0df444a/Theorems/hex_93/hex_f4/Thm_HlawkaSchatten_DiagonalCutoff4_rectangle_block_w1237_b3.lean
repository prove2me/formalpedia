-- Prove2me | Theorems.hex_93.hex_f4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1237_b3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1237_b3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:11:43.950397+00:00
-- url     : https://prove2.me/theorems/93f4c3bc-f483-4c44-928c-bca6324bc821
-- title:
--   Hlawka rectangular localization block 4 on [8429/2048,4215/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1237_b3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8429/2048 : ℝ) ≤ p) (hpb : p ≤ (4215/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (151330613/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (14101/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11473/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(31123/50000 : ℝ) ≤ X j i ∧ X j i ≤ -(59373/100000 : ℝ) else (40047/50000 : ℝ) ≤ X j i ∧ X j i ≤ (16667/20000 : ℝ) := by sorry
