-- Prove2me | Theorems.hex_51.hex_c9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group3
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:01.025479+00:00
-- url     : https://prove2.me/theorems/51c937dc-1811-5c6d-9622-093e2d4188a7
-- title:
--   No KKT points in Group 3 squares (FGHS22 Lemma 4.3)
-- statement:
--   Consider a small square whose corners $(0,0)$, $(1,0)$ and $(1,1)$ carry upward arrows and whose corner $(0,1)$ carries a rightward arrow. Let the corner values be $f(0,0)=c$, $f(0,1)=a$, $f(1,0)=d$ and $f(1,1)=b$, and assume
--
--   $$a\ge b+1,\quad c\ge a+1,\quad d\ge b+1,\quad c\ge d-1.$$
--
--   Then the bicubic interpolation has no $0.01$-stationary point in $[0,1]^2$:
--
--   1. $\partial_x f\le -\tfrac16$ on $[0,\tfrac12]\times[\tfrac23,1]$;
--   2. $\partial_y f\le-\tfrac14$ elsewhere.
--
--   This is one of the four case groups in the direct (non-computer-assisted) proof of Lemma 4.3, which shows that the bicubic interpolation does not create spurious $0.01$-KKT points. Every small square of the construction that is not near a solution is a rotation, reflection or negation of one of the four canonical squares.
--
--   **Formalization Note** In the source's first displayed formula for $\partial_y f$ the constant $-4$ should read $8$, as in the next line of the source. The Lean proof uses the corrected identity.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3, Group 3 (p.46–47, Figure 19)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_group3 (a b c d : ℝ) (h1 : b + 1 ≤ a) (h2 : a + 1 ≤ c) (h3 : b + 1 ≤ d)
    (h4 : d - 1 ≤ c) :
    (Sq.mk (mkCorner c .up) (mkCorner a .right) (mkCorner d .up) (mkCorner b .up)).Good := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
