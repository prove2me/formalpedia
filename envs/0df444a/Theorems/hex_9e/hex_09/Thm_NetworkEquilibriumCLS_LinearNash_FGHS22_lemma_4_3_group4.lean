-- Prove2me | Theorems.hex_9e.hex_09.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_group4
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_group4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:11.287393+00:00
-- url     : https://prove2.me/theorems/9e092207-16c9-4f6e-b9bd-cb8e6fcc936c
-- title:
--   No KKT points in Group 4 squares (FGHS22 Lemma 4.3)
-- statement:
--   Consider a small square whose corner $(0,0)$ carries a rightward arrow and whose other three corners carry upward arrows. Let the corner values be $f(0,0)=c$, $f(0,1)=a$, $f(1,0)=d$ and $f(1,1)=b$, and assume
--
--   $$c\ge a+1,\quad d\ge b+1,\quad c\ge d+1,\quad a\ge b-1.$$
--
--   Then the bicubic interpolation has no $0.01$-stationary point in $[0,1]^2$:
--
--   1. $\partial_x f\le-\tfrac16$ on $[0,\tfrac12]\times[0,\tfrac13]$;
--   2. $\partial_y f\le -\tfrac18$ elsewhere.
--
--   This is one of the four case groups in the direct (non-computer-assisted) proof of Lemma 4.3, which shows that the bicubic interpolation does not create spurious $0.01$-KKT points. Every small square of the construction that is not near a solution is a rotation, reflection or negation of one of the four canonical squares.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3, Group 4 (p.47–48, Figure 19)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_group4 (a b c d : ℝ) (h1 : a + 1 ≤ c) (h2 : b + 1 ≤ d) (h3 : d + 1 ≤ c)
    (h4 : b - 1 ≤ a) :
    (Sq.mk (mkCorner c .right) (mkCorner a .up) (mkCorner d .up) (mkCorner b .up)).Good := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
