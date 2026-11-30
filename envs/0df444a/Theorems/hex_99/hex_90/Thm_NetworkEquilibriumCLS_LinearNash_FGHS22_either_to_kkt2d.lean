-- Prove2me | Theorems.hex_99.hex_90.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_to_kkt2d
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.either_to_kkt2d
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:33.116773+00:00
-- url     : https://prove2.me/theorems/9990a0b1-a7cc-40e7-a399-8aa587489cea
-- title:
--   Either-Solution(End-of-Line, Iter) reduces to 2D-KKT
-- statement:
--   **Theorem 4.1 of FGHS22.** Either-Solution(End-of-Line, Iter) reduces in polynomial time to the KKT problem on the unit square $[0,1]^2$, and the KKT instances produced satisfy all promises.
--
--   Given an End-of-Line instance on $[2^n]$ and an Iter instance, FGHS22 build, in polynomial time, well-behaved arithmetic circuits for a continuously differentiable $f:[0,1]^2\to\mathbb R$ and for $\nabla f$. The function $f$ is defined on an exponentially fine grid by embedding the End-of-Line graph as green and orange paths, and the Iter instance through the PLS-Labyrinth. It is extended by bicubic interpolation, so that $f$ is $C^1$ with $L$-Lipschitz gradient. They also give $\varepsilon,L$ such that every $\varepsilon$-KKT point of $f$ on $[0,1]^2$ yields, in polynomial time, a solution of the End-of-Line instance or of the Iter instance.
--
--   This is the main technical result of 'The Complexity of Gradient Descent: CLS = PPAD ∩ PLS'.
--
--   **Formalization Note** The target is the promise problem `kkt2dSearch`, whose valid instances satisfy the Lipschitz and Taylor promises; FGHS22 note that their hard instances always satisfy the promises. End-of-Line is `QuasiStrictNE.EndOfLine`, Iter is `ConstrSOSP.Iter`, and the pair problem is `EitherSolution`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Theorem 4.1 (Section 4, pp. 22-45) and the remark on promise versions (Section 2.3, p. 8)

import Mathlib
import Definitions.hex_2b.hex_28.Def_NetworkEquilibriumCLS_LinearNash_EitherSolution
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine
import Definitions.hex_c0.hex_a9.Def_ConstrSOSP_Iter

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem either_to_kkt2d :
    SearchReduces (EitherSolution QuasiStrictNE.EndOfLine ConstrSOSP.Iter) kkt2dSearch := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
