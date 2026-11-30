-- Prove2me | Theorems.hex_ce.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1599_b2
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1599_b2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:55:30.10267+00:00
-- url     : https://prove2.me/theorems/cee94a35-42c3-4108-91b7-a7a1b17fc611
-- title:
--   Hlawka rectangular localization block 3 on [4711/1024,4715/1024]
-- statement:
--   Under the normalized frame, sign and initial pair-tail bounds displayed formally, the displayed refined tail bounds or coordinate box hold throughout the stated exponent interval.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_block_w1599_b2 (p A d : ℝ) (hA : A ≤ 3) (hpa : (4711/1024 : ℝ) ≤ p) (hpb : p ≤ (4715/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (171089323/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (16359/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (10361/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(12977/20000 : ℝ) ≤ X j i ∧ X j i ≤ -(2323/4000 : ℝ) else (80211/100000 : ℝ) ≤ X j i ∧ X j i ≤ (87711/100000 : ℝ) := by sorry
