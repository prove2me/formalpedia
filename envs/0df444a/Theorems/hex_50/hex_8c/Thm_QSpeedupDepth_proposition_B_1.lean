-- Prove2me | Theorems.hex_50.hex_8c.Thm_QSpeedupDepth_proposition_B_1
-- name    : QSpeedupDepth.proposition_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:55.909218+00:00
-- url     : https://prove2.me/theorems/508cac3f-f27e-5476-ba76-5dee4f3652e2
-- title:
--   Proposition B.1 (p. 49): hybrid method for t-parallel algorithms
-- statement:
--   For every $t$-parallel $d$-round algorithm and $x,y\in\{0,1\}^N$: (i) $\|\psi^{(1)}(x)-\psi^{(1)}(y)\|_2=0$; (ii) for $r\in\{2,\dots,d\}$, $\|\psi^{(r)}(x)-\psi^{(r)}(y)\|\le\|\psi^{(r-1)}(x)-\psi^{(r-1)}(y)\|+2\|\Pi_{\cap\Delta(x,y)}\psi^{(r-1)}(x)\|$, and the same with $\psi^{(r-1)}(y)$ in the last term; (iii) with $f(x)=\|M_0\Psi(x)\|^2$, $\|\Psi(x)-\Psi(y)\|^2\ge(\sqrt{f(x)}-\sqrt{f(y)})^2+(\sqrt{1-f(x)}-\sqrt{1-f(y)})^2$. Here $\Pi_{\cap B}=\sum_{S\cap B\ne\emptyset}\Pi_S^{(t)}$.
--
--   Differences from the source:
--   - encoding: (iii) 'if f(x) = ‖M_0 Ψ(x)‖² and f(y) = …' → stated for f = A.acc; reason: the acceptance probability is ‖M_0 Ψ(x)‖² by definition
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Proposition B.1, p. 49

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Proposition B.1** (hybrid method, parallel queries; arXiv:2608.19158v1, p. 49). For a
`t`-parallel `d`-round algorithm and `x, y`: (i) `‖ψ^{(1)}(x) − ψ^{(1)}(y)‖ = 0`; (ii) for
`r ∈ {2, …, d}`, `‖ψ^{(r)}(x) − ψ^{(r)}(y)‖ ≤ ‖ψ^{(r−1)}(x) − ψ^{(r−1)}(y)‖ + 2‖Π_{∩∆(x,y)} ψ^{(r−1)}(x)‖`
and the same with `ψ^{(r−1)}(y)`; (iii) `‖Ψ(x) − Ψ(y)‖² ≥ (√f(x) − √f(y))² + (√(1−f(x)) − √(1−f(y)))²`. -/
theorem proposition_B_1 : ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (x y : Cube N),
    ‖A.psi 1 x - A.psi 1 y‖ = 0 ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ d →
      ‖A.psi r x - A.psi r y‖ ≤
          ‖A.psi (r - 1) x - A.psi (r - 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (r - 1) x)‖ ∧
      ‖A.psi r x - A.psi r y‖ ≤
          ‖A.psi (r - 1) x - A.psi (r - 1) y‖ + 2 * ‖projHit (delta x y) (A.psi (r - 1) y)‖) ∧
    (Real.sqrt (A.acc x) - Real.sqrt (A.acc y)) ^ 2 +
        (Real.sqrt (1 - A.acc x) - Real.sqrt (1 - A.acc y)) ^ 2 ≤
      ‖A.finalState x - A.finalState y‖ ^ 2 := by sorry

end QSpeedupDepth
