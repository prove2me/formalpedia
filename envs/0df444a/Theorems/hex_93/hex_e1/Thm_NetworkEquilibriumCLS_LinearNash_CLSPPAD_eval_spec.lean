-- Prove2me | Theorems.hex_93.hex_e1.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_eval_spec
-- name    : NetworkEquilibriumCLS.LinearNash.CLSPPAD.eval_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:49:00.51503+00:00
-- url     : https://prove2.me/theorems/93e1c481-dea4-51e8-9924-455cc185d5f7
-- title:
--   CLS $\subseteq$ PPAD: the instance readers and the exact circuit evaluator are correct
-- statement:
--   Let $C=(\text{gates},\text{output},\varepsilon,L)$ be a valid instance of 3D-Continuous-Localopt (a well-behaved straight-line arithmetic circuit with three inputs and four outputs, $\varepsilon>0$, $L>0$), and let $s=\mathrm{enc}(C)$ be its binary code. Then the concrete readers of the reduction CLS $\le$ End-of-Line recover the instance exactly:
--
--   1. the accuracy and Lipschitz constant are read correctly: $\mathrm{epsOf}(s)=\varepsilon$ and $\mathrm{lipOf}(s)=L$;
--   2. the grid $M=2^{2|s|+3}$ is fine enough:
--   $$L\,(36L+12)\;\le\;\varepsilon\,M;$$
--   3. for every rational point $x\in\mathbb{Q}^3$ and every output index $j\in\{0,1,2,3\}$, the clipped exact evaluation computed by the budgeted evaluator equals the clipped real output of the circuit:
--   $$\operatorname{clip}\bigl(\mathrm{evq}(s,x)_j\bigr)=\operatorname{clip}\bigl(C_j(x)\bigr),\qquad \operatorname{clip}(t)=\max(0,\min(1,t)).$$
--
--   Item 3 says that the polynomial-time evaluator (exact rational arithmetic with a size budget) computes the potential $p$ and the neighbour map $g$ of the instance exactly; this relies on the well-behavedness of the circuit (on every path to an output, the number of true multiplications is at most $\log_2$ of the description size), which keeps all intermediate values of polynomial bit length. Item 2 is the choice of the triangulation size in the proof that CLS $\subseteq$ PPAD: in a fully labelled simplex of mesh $1/M$ the point $x$ satisfies $\|g(x)-x\|_\infty\le(36L+12)/M$, which is at most $\varepsilon/L$.
--
--   **Formalization Note** `epsOf`, `lipOf`, `evq`, `clipQ` are from the platform definition `NetworkEquilibriumCLS_LinearNash_CLSPPAD`; `circuitOutputs` already includes the clipping to $[0,1]$.
-- source:
--   Daskalakis–Papadimitriou, Continuous Local Search, SODA 2011, https://doi.org/10.1137/1.9781611973082.62, Section 2 (Theorem: CLS ⊆ PPAD, via Brouwer/Sperner on a fine triangulation); Papadimitriou 1994, On the complexity of the parity argument and other inefficient proofs of existence, JCSS 48(3), Section 3 (Sperner/Brouwer in PPAD); Fearnley–Goldberg–Hollender–Savani 2022, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, arXiv:2011.01929, Definition 4 (3D-Continuous-Localopt).

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD

namespace NetworkEquilibriumCLS.LinearNash.CLSPPAD

theorem eval_spec (C : CLSInstance) (hC : C.Valid) :
    epsOf (encCLS C) = C.epsilon ∧ lipOf (encCLS C) = C.lipschitz ∧
    C.lipschitz * (36 * C.lipschitz + 12) ≤
      C.epsilon * (ContiguousCake597.Approximate.MEM.Mof (encCLS C) : ℚ) ∧
    ∀ (x : Fin 3 → ℚ) (j : Fin 4),
      ((clipQ ((evq (encCLS C) (List.ofFn x)).getD j.val 0) : ℚ) : ℝ) =
        circuitOutputs C (fun i => (x i : ℝ)) j := by sorry

end NetworkEquilibriumCLS.LinearNash.CLSPPAD
