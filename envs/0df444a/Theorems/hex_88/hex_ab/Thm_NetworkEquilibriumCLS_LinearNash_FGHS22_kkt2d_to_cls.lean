-- Prove2me | Theorems.hex_88.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt2d_to_cls
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt2d_to_cls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:14.159504+00:00
-- url     : https://prove2.me/theorems/88ab74ed-5d33-541b-af79-51872a9f706b
-- title:
--   2D-KKT lies in CLS
-- statement:
--   **2D-KKT lies in CLS.** The promise problem 2D-KKT reduces in polynomial time to 3D-Continuous-Localopt.
--
--   An instance of 2D-KKT consists of $\varepsilon,L>0$ and an arithmetic circuit computing a function $f:[0,1]^2\to\mathbb R$, under the promise that $f$ and $\nabla f$ are $L$-Lipschitz and that the first-order Taylor bound holds. A solution is a rational point $x\in[0,1]^2$ satisfying the $\varepsilon$-KKT conditions for minimizing $f$ over the box.
--
--   The reduction runs projected gradient descent $x\mapsto\Pi_{[0,1]^2}\bigl(x-\tfrac1L\nabla f(x)\bigr)$ with potential $f$, rescaled into a 3D-Continuous-Localopt instance by embedding the square as a face of the cube. Every approximate fixed point of the descent map is an $\varepsilon$-KKT point. A Lipschitz violation cannot occur under the promise.
--
--   This is the containment $\text{2D-KKT}\in\mathrm{CLS}$ (FGHS22, Section 5), which together with Theorem 4.1 shows that 2D-KKT is CLS-complete.
--
--   **Formalization Note** 3D-Continuous-Localopt is the platform's `clsSearch`, with clipped circuit outputs and Lipschitz-violation answers.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 5, Propositions 5.2–5.5 (KKT ≤ GD-Local-Search ≤ General-Continuous-Localopt ∈ CLS)

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt2d_to_cls : SearchReduces kkt2dSearch clsSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
