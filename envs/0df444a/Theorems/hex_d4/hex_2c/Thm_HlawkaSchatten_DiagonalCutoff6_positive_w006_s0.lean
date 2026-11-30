-- Prove2me | Theorems.hex_d4.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w006_s0
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w006_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:29:03.02967+00:00
-- url     : https://prove2.me/theorems/d42c710a-a99a-4ce3-8170-52bfddd10981
-- title:
--   Symmetric Hlawka tail refinement 1 on [195/32, 391/64]
-- statement:
--   Let $p\in[195/32,391/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=234521/100000$, $A=75981/50000$, and $d=41751/50000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(1)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(54583/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w006_s0 (p : ℝ) (hpa : (195/32 : ℝ) ≤ p) (hpb : p ≤ (391/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (234521/100000 : ℝ) (75981/50000 : ℝ) (41751/50000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (1 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (54583/100000 : ℝ)*pair X i i := by sorry
