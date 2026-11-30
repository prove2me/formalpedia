-- Prove2me | Theorems.hex_b2.hex_5f.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w029_s2
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w029_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:47:26.012519+00:00
-- url     : https://prove2.me/theorems/b25f1080-30bd-40c2-be89-b61bff9f3264
-- title:
--   Symmetric Hlawka tail refinement 3 on [207/32, 13/2]
-- statement:
--   Let $p\in[207/32,13/2]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=62713/25000$, $A=29871/20000$, and $d=84379/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(22199/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(3721/20000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w029_s2 (p : ℝ) (hpa : (207/32 : ℝ) ≤ p) (hpb : p ≤ (13/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (62713/25000 : ℝ) (29871/20000 : ℝ) (84379/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (22199/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (3721/20000 : ℝ)*pair X i i := by sorry
