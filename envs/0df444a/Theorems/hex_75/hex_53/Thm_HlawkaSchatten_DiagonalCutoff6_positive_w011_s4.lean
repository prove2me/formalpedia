-- Prove2me | Theorems.hex_75.hex_53.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w011_s4
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w011_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:37:18.720201+00:00
-- url     : https://prove2.me/theorems/7553593f-cdac-435e-8d98-39b695301f0a
-- title:
--   Symmetric Hlawka tail refinement 5 on [395/64, 99/16]
-- statement:
--   Let $p\in[395/64,99/16]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=118957/50000$, $A=7569/5000$, and $d=20923/25000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(8703/50000)M_i$ for $h\ne i$. Then
--   $$|(V_i)_h|\le(3481/20000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w011_s4 (p : ℝ) (hpa : (395/64 : ℝ) ≤ p) (hpb : p ≤ (99/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (118957/50000 : ℝ) (7569/5000 : ℝ) (20923/25000 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (8703/50000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (3481/20000 : ℝ)*pair X i i := by sorry
