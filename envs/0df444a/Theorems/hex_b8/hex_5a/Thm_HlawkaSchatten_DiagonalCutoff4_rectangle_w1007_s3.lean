-- Prove2me | Theorems.hex_b8.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1007_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1007_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:55:59.912021+00:00
-- url     : https://prove2.me/theorems/b85a6556-f8ae-4038-86c5-09e69f9bd38c
-- title:
--   Hlawka positive-tail refinement 4 near exponent four
-- statement:
--   Let $p\in[8199/2048,1025/256]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=73423319/50000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(8427/100000)M_i$ and $(529/3125)M_i$. Then every pair tail lies between $(10197/100000)M_i$ and $(14991/100000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1007_s3 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8199/2048 : ℝ) ≤ p) (hpb : p ≤ (1025/256 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73423319/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (529/3125 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (8427/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (10197/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (14991/100000 : ℝ)*pair X i i := by sorry
