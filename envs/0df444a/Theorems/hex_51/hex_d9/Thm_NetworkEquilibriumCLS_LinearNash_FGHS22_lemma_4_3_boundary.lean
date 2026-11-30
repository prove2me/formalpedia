-- Prove2me | Theorems.hex_51.hex_d9.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_boundary
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3_boundary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:00.988309+00:00
-- url     : https://prove2.me/theorems/51d93ce2-342c-501a-8be9-0aa3287b55d0
-- title:
--   No KKT points on the boundary of the domain (FGHS22 Lemma 4.3)
-- statement:
--   Consider a small square touching the boundary of the domain with its left edge, and let $c=f(0,0)$ and $a=f(0,1)$ be the values at its left corners. The arrows at the right corners are arbitrary. On the left edge $\{x=0,\ 0\le y\le1\}$:
--
--   1. **Case (i).** If both left arrows point right, then $\partial_x f(0,y)=-\tfrac12<-0.01$.
--   2. **Case (ii).** If both left arrows point up and $c\ge a+1$, then $\partial_y f(0,y)\le-\tfrac12<-0.01$.
--   3. **Case (iii).** If the arrow at $(0,0)$ points up, the arrow at $(0,1)$ points right, and $c\ge a+1$, then $\partial_x f(0,y)<-0.01$ or $\partial_y f(0,y)<-0.01$.
--
--   Hence $-\nabla f$ never points straight outside the domain along such an edge, and there are no $0.01$-KKT points on the boundary of the domain.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, proof of Lemma 4.3, paragraph 'Boundary', cases (i)–(iii) (p.48–49)

import Mathlib
import Definitions.hex_d9.hex_2e.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Bicubic

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem lemma_4_3_boundary (c a : ℝ) (r0 r1 : Corner) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .right) (mkCorner a .right) r0 r1).fx 0 y < -(1/100)) ∧
    (a + 1 ≤ c → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .up) (mkCorner a .up) r0 r1).fy 0 y < -(1/100)) ∧
    (a + 1 ≤ c → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fx 0 y < -(1/100) ∨
      (Sq.mk (mkCorner c .up) (mkCorner a .right) r0 r1).fy 0 y < -(1/100)) := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
