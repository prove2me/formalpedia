-- Prove2me | Theorems.hex_cb.hex_95.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s9
-- name    : HlawkaSchatten.DiagonalCutoff4.rectangle_w1009_s9
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:58:28.437693+00:00
-- url     : https://prove2.me/theorems/cb956f81-63d6-46d5-80a8-7da67038692b
-- title:
--   Hlawka positive-tail refinement 10 near exponent four
-- statement:
--   Let $p\in[8201/2048,4101/1024]$, $A\le3$, and $d\in\mathbb R$. Let $X$ satisfy the normalized frame conditions with $k=73442727/50000000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Suppose every pair tail is nonnegative and lies between $(11171/100000)M_i$ and $(13967/100000)M_i$. Then every pair tail lies between $(11171/100000)M_i$ and $(6983/50000)M_i$.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.rectangle_w1009_s9 (p A d : ℝ) (hA : A ≤ 3) (hpa : (8201/2048 : ℝ) ≤ p) (hpb : p ≤ (4101/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73442727/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (13967/100000 : ℝ)*pair X i i)
    (hlower : ∀ i h, i ≠ h → (11171/100000 : ℝ)*pair X i i ≤ pair X i h) :
    ∀ i h, i ≠ h → (11171/100000 : ℝ)*pair X i i ≤ pair X i h ∧ |pair X i h| ≤ (6983/50000 : ℝ)*pair X i i := by sorry
