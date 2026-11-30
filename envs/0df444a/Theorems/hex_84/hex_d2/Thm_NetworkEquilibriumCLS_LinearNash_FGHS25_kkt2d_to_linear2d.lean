-- Prove2me | Theorems.hex_84.hex_d2.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_kkt2d_to_linear2d
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.kkt2d_to_linear2d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:38:17.837896+00:00
-- url     : https://prove2.me/theorems/84d2a8f7-5412-48ef-b183-41fd1c1b0929
-- title:
--   Promise 2D-KKT reduces to 2D-linear-KKT
-- statement:
--   **The reduction behind Proposition 4.1 of FGHS25.** There is a polynomial-time search reduction from the promise 2D-KKT problem to 2D-linear-KKT.
--
--   Given well-behaved circuits for $h$ and $\nabla h$ on $[0,1]^2$ with $L$-Lipschitz gradient and a precision $\varepsilon$, one rescales so that $h\in[0.49,0.51]$, $\nabla h\in[-0.001,0.001]^2$ and $L\le1/100$, chooses a grid of side $\ell=1/(2n-1)\le\varepsilon/100$, and builds a truncated linear circuit $C$ computing a robust *mesa construction*
--   $$f(x)=\max_{p\in G}M\big(x;p,A_p,g(p)\big),$$
--   whose mesas carry values $a(p)\approx h(p)$ and half-gradients $g(p)\approx\nabla h(p)/2$ (Lemma 4.5). Then every point satisfying the $\varepsilon/3$-KKT conditions for the $\delta$-generalized circuit gradient of $C$ satisfies the $\varepsilon$-KKT conditions for $h$ (Claim 4, using Lemmas 4.2–4.4).
--
--   Combined with the CLS-hardness of promise 2D-KKT (FGHS22), this proves Proposition 4.1: 2D-linear-KKT is CLS-hard.
--
--   **Formalization Note** Source: `kkt2dSearch` (definition `NetworkEquilibriumCLS_LinearNash_KKT2DPromise`); target: `linear2dSearch` (definition `NetworkEquilibriumCLS_LinearNash_LinearKKT2D`); reductions are Levin search reductions with Cook-machine polynomial-time maps.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Section 4 (Proposition 4.1, Lemmas 4.2-4.4, Section 4.3 with Claims 3-4) and Section 5 (Lemma 4.5), pp. 24-

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D

namespace NetworkEquilibriumCLS.LinearNash.FGHS25

theorem kkt2d_to_linear2d : SearchReduces FGHS22.kkt2dSearch linear2dSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25
