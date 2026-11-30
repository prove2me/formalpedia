-- Prove2me | Theorems.hex_c1.hex_87.Thm_HlawkaSchatten_DiagonalCutoff6_positive_w062_box
-- name    : HlawkaSchatten.DiagonalCutoff6.positive_w062_box
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:58:02.392983+00:00
-- url     : https://prove2.me/theorems/c187fc6e-776b-4277-837b-612794d73a48
-- title:
--   Diagonal Hlawka coordinate box on [125/16, 63/8]
-- statement:
--   Let $p\in[125/16,63/8]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=310173/100000$, $A=142659/100000$, and $d=543/625$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. Assume all six tail coordinates are nonnegative and $|(V_i)_h|\le(743/4000)M_i$ for $h\ne i$. Then
--   $$-18981/25000\le X_{ii}\le-59861/100000,\qquad 83447/100000\le X_{ji}\le 3092/3125\quad(j\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.positive_w062_box (p : ℝ) (hpa : (125/16 : ℝ) ≤ p) (hpb : p ≤ (63/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (310173/100000 : ℝ) (142659/100000 : ℝ) (543/625 : ℝ) X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (743/4000 : ℝ)*pair X i i) :
    ∀ j i, if j=i then -(18981/25000 : ℝ) ≤ X j i ∧ X j i ≤ -(59861/100000 : ℝ) else (83447/100000 : ℝ) ≤ X j i ∧ X j i ≤ (3092/3125 : ℝ) := by sorry
