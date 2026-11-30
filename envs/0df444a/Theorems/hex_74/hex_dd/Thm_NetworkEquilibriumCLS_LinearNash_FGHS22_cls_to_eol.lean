-- Prove2me | Theorems.hex_74.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_cls_to_eol
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.cls_to_eol
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:05.531173+00:00
-- url     : https://prove2.me/theorems/74ddc5ec-397a-57a4-8335-1bf395510763
-- title:
--   3D-Continuous-Localopt lies in PPAD
-- statement:
--   **CLS ⊆ PPAD.** The canonical CLS-complete problem 3D-Continuous-Localopt reduces in polynomial time to End-of-Line.
--
--   Given $\varepsilon,L>0$ and well-behaved arithmetic circuits for $p:[0,1]^3\to[0,1]$ and $g:[0,1]^3\to[0,1]^3$, one can build in polynomial time an End-of-Line instance such that every solution of it yields either an approximate local optimum $x\in[0,1]^3$ with $p(g(x))\ge p(x)-\varepsilon$, or a pair of points witnessing that $p$ or $g$ violates $L$-Lipschitz continuity.
--
--   This is the PPAD half of the containment CLS ⊆ PPAD ∩ PLS proved by Daskalakis and Papadimitriou when they introduced CLS. FGHS22 use it, together with their Theorem 4.1, to show CLS = PPAD ∩ PLS.
--
--   **Formalization Note** 3D-Continuous-Localopt is the platform's `clsSearch` and End-of-Line is `QuasiStrictNE.EndOfLine` (circuits $S,P$ on $\{0,1\}^n$ with source $0^n$).
-- source:
--   Daskalakis, Papadimitriou, Continuous Local Search, SODA 2011 (CLS ⊆ PPAD ∩ PLS), as restated in Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 2.2 and Theorem 6.1 (p. 8, 'CLS ⊆ PPAD ∩ PLS [21]')

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem cls_to_eol : SearchReduces clsSearch QuasiStrictNE.EndOfLine := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
