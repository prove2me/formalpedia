-- Prove2me | Theorems.hex_cf.hex_72.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt_grad_bound
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS22.kkt_grad_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:47:39.781443+00:00
-- url     : https://prove2.me/theorems/cf7249ce-a803-55ab-9d4e-c76f562148eb
-- title:
--   Gradients of a valid 2D-KKT instance are bounded by twice its Lipschitz constant
-- statement:
--   Let $C$ be a valid instance of promise 2D-KKT on $[0,1]^2$, with function $f$, gradient circuit $g=\nabla f$ and constant $L$. The promise says that, for all $x,y\in[0,1]^2$,
--   $$|f(x)-f(y)|\le L\|x-y\|,\qquad |f(y)-f(x)-g(x)\cdot(y-x)|\le\tfrac L2\|y-x\|^2 .$$
--   Then every component of the computed gradient is bounded on the cube:
--   $$|g_i(x)|\le 2L\qquad\text{for all }x\in[0,1]^2,\ i\in\{1,2\}.$$
--
--   The bound is what allows the scaling $c=\Theta(1/L)$ in the reductions from 2D-KKT, for example in the proof of Lemma 4.5 of FGHS25, to make all scaled gradients uniformly small.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929; used in FGHS25 (Quadratic-KKT is CLS-hard), proof of Lemma 4.5 (scaling of the 2D-KKT instance)

import Mathlib
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

theorem kkt_grad_bound (C : KKTInstance) (hC : C.Valid) (x : Fin 2 → ℝ) (hx : InCube x)
    (i : Fin 2) : |kktGrad C x i| ≤ 2 * C.lipschitz := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS22
