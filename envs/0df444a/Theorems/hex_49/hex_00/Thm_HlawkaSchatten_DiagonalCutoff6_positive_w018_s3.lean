-- Prove2me | Theorems.hex_49.hex_00.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w018_s3
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w018_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:43:37.616654+00:00
-- url     : https://prove2.me/theorems/49001bb4-02ae-4cae-89af-6810c2402a73
-- title:
--   Symmetric Hlawka tail refinement 4 on [201/32, 403/64]
-- statement:
--   Let $p\in[201/32,403/64]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=15167/6250$, $A=753/500$, and $d=5247/6250$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(17347/100000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(8637/50000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w018_s3 (p : ℝ) (hpa : (201/32 : ℝ) ≤ p) (hpb : p ≤ (403/64 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (15167/6250 : ℝ) (753/500 : ℝ) (5247/6250 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (17347/100000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (8637/50000 : ℝ)*pair X i i := by sorry
