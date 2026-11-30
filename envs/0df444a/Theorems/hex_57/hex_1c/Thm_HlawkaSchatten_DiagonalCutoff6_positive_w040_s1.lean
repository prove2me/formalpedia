-- Prove2me | Theorems.hex_57.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w040_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w040_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:51:09.172726+00:00
-- url     : https://prove2.me/theorems/571c0c4b-54f4-43f1-9a22-698f1098dc7a
-- title:
--   Symmetric Hlawka tail refinement 2 on [109/16, 219/32]
-- statement:
--   Let $p\in[109/16,219/32]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=265919/100000$, $A=9207/6250$, and $d=17021/20000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(48009/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(5059/25000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w040_s1 (p : ℝ) (hpa : (109/16 : ℝ) ≤ p) (hpb : p ≤ (219/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (265919/100000 : ℝ) (9207/6250 : ℝ) (17021/20000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (48009/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (5059/25000 : ℝ)*pair X i i := by sorry
