-- Prove2me | Theorems.hex_c8.hex_e0.Thm_FatkhullinPolyak_Flow_gradient_flow_grad_tendsto_zero
-- name    : FatkhullinPolyak.Flow.gradient_flow_grad_tendsto_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:39:39.679347+00:00
-- url     : https://prove2.me/theorems/c8e04f03-9a70-4848-8431-569a45f0d57f
-- title:
--   Along the gradient flow, $\nabla f(K_t)\to0$
-- statement:
--   Let $A,B,C,Q,R,\Sigma$ be as in the standing assumptions ($B\neq0$, $\operatorname{rank}C=r$, $Q,R,\Sigma\succ0$) and let $K_0\in\mathcal S$. If $K_t$ is any solution on $[0,\infty)$ of the gradient flow (4.1), $\dot K=-\nabla f(K)$, $K(0)=K_0$, then
--
--   $$\lim_{t\to\infty}\|\nabla f(K_t)\|_F=0 .$$
--
--   This is the first half of (4.2) in Theorem 4.1 (output feedback). It follows from the energy identity $\frac{d}{dt}f(K_t)=-\|\nabla f(K_t)\|_F^2$, which makes $\int_0^\infty\|\nabla f(K_t)\|_F^2\,dt\le f(K_0)$ finite, together with the uniform continuity of $t\mapsto\nabla f(K_t)$ that comes from $L$-smoothness of $f$ on the compact sublevel set $\mathcal S_0$.
-- source:
--   Fatkhullin, Polyak, Optimizing Static Linear Feedback: Gradient Method, arXiv:2004.09875v2, p. 10, Theorem 4.1, eq. (4.2) (first part); proof p. 18, Appendix D.1

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_49.hex_16.Def_FatkhullinPolyak_Flow_GradientFlow

namespace FatkhullinPolyak.Flow

open Matrix Filter Topology

theorem gradient_flow_grad_tendsto_zero {n m r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hC : C.rank = r) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin r) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (hK : IsGradFlow A B C Q R Sig K₀ K) :
    Tendsto (fun t => frobNorm (grad A B C Q R Sig (K t))) atTop (𝓝 0) := by sorry

end FatkhullinPolyak.Flow
