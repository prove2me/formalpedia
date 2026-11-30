-- Prove2me | Theorems.hex_ac.hex_08.Thm_HlawkaSchatten_DiagonalCutoff6_sign_e000_c14_s1
-- name    : HlawkaSchatten.DiagonalCutoff6.sign_e000_c14_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-27T19:09:37.276513+00:00
-- url     : https://prove2.me/theorems/ac0832f1-b329-41ca-a9e0-dca6db44d214
-- title:
--   Hlawka sign class 15, step 2, on [6, 49/8]
-- statement:
--   Let $p\in[6,49/8]$ and let $X$ satisfy the normalized signed-coordinate constraints with $k=115229/50000$, $A=152691/100000$, and $d=83267/100000$. Write $V_i=\sum_{j\ne i}X_j$ and $M_i=(V_i)_i$. The signs of $(V_0)_1,(V_0)_2,(V_1)_0,(V_1)_2,(V_2)_0,(V_2)_1$ are [0, 1, 1, 1, 1, 1], where 1 means nonnegative and 0 means nonpositive. Assume $|(V_i)_h|\le(28967/50000)M_i$ for $h\ne i$. Then $$|(V_i)_h|\le(12853/50000)M_i\quad(h\ne i).$$
-- source:
--   Sharp diagonal Hlawka campaign, cutoff-6 signed localization: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Signed-tail majorant: https://prove2.me/theorems/bcc29d84-0329-4119-8e6b-e33624b0ec4a . Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff6.sign_e000_c14_s1 (p : ℝ) (hpa : (6 : ℝ) ≤ p) (hpb : p ≤ (49/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (115229/50000 : ℝ) (152691/100000 : ℝ) (83267/100000 : ℝ) X)
    (sign0 : (X 1 1+X 2 1) ≤ 0)
    (sign1 : 0 ≤ (X 1 2+X 2 2))
    (sign2 : 0 ≤ (X 0 0+X 2 0))
    (sign3 : 0 ≤ (X 0 2+X 2 2))
    (sign4 : 0 ≤ (X 0 0+X 1 0))
    (sign5 : 0 ≤ (X 0 1+X 1 1))
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (28967/50000 : ℝ)*pair X i i) :
    ∀ i h, i ≠ h → |pair X i h| ≤ (12853/50000 : ℝ)*pair X i i := by sorry
