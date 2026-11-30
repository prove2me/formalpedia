-- Prove2me | Theorems.hex_d1.hex_73.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_linear2d_cls_hard
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.linear2d_cls_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:32.055424+00:00
-- url     : https://prove2.me/theorems/d173f9a2-f97f-5644-9931-b1e0960bc744
-- title:
--   2D-linear-KKT is CLS-hard
-- statement:
--   **2D-linear-KKT is CLS-hard** (FGHS25, Sections 4 and 5).
--
--   For every search problem $R$ in CLS there is a polynomial-time search reduction from $R$ to 2D-linear-KKT: given $\varepsilon,\delta>0$ and a two-input truncated linear circuit $C$, find $y\in[0,1]^2$ satisfying the $\varepsilon$-KKT conditions with respect to some element of the $\delta$-generalized circuit gradient $\tilde\partial_\delta C(y)$.
--
--   Together with the reduction from 2D-linear-KKT to quadratic-KKT (Proposition 3.1), this gives the CLS-hardness of quadratic-KKT (Theorem 2.1).
--
--   **Formalization Note** CLS and CLS-hardness are the platform's notions over the canonical three-dimensional Continuous-Localopt problem `clsSearch`; 2D-linear-KKT is `linear2dSearch` from the definition `NetworkEquilibriumCLS_LinearNash_LinearKKT2D`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 2.1 (after Definition 2: 'we establish in Section 4 that this problem is CLS-hard') and Sections 4-5, Proposition 4.1 (pp. 14, 25-)

import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem linear2d_cls_hard : CLSHard linear2dSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
