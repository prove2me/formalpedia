-- Prove2me | Theorems.hex_ce.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1004_box
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1004_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:02:25.552393+00:00
-- url     : https://prove2.me/theorems/cec09401-da5a-4aed-b608-153164f87cc4
-- title:
--   Hlawka positive-tail coordinate box near exponent four
-- statement:
--   Let $p\in[2049/512,8197/2048]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=146788419/100000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(2791/25000)M_i$ and $(13963/100000)M_i$. Then $-62223/100000\le X_{ii}\le-11839/20000$ and $127/160\le X_{ji}\le8281/10000$ for $j\ne i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1004_box (p A d : ℝ) (hA : A ≤ 3) (hpa : (2049/512 : ℝ) ≤ p) (hpb : p ≤ (8197/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (146788419/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13963/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (2791/25000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ j i, if j=i then -(62223/100000 : ℝ) ≤ X j i ∧ X j i ≤ -(11839/20000 : ℝ) else (127/160 : ℝ) ≤ X j i ∧ X j i ≤ (8281/10000 : ℝ) := by sorry
