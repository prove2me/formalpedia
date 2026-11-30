-- Prove2me | Theorems.hex_b2.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w058_s3
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w058_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:57:30.555551+00:00
-- url     : https://prove2.me/theorems/b2e817e2-5243-44e3-830c-ebb15fc474d3
-- title:
--   Symmetric Hlawka tail refinement 4 on [121/16, 61/8]
-- statement:
--   Let $p\in[121/16,61/8]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=299057/100000$, $A=71841/50000$, and $d=86477/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(18939/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(18939/100000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w058_s3 (p : ℝ) (hpa : (121/16 : ℝ) ≤ p) (hpb : p ≤ (61/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (299057/100000 : ℝ) (71841/50000 : ℝ) (86477/100000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (18939/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (18939/100000 : ℝ)*pair X i i := by sorry
