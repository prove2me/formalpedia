-- Prove2me | Theorems.hex_73.hex_93.Thm_SanderAblinPeyre2022_prop1
-- name    : SanderAblinPeyre2022.prop1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:31:33.965159+00:00
-- url     : https://prove2.me/theorems/73939575-5996-547e-a8ac-3326fe8384cd
-- title:
--   Proposition 1: ResNet versus Neural ODE error bound
-- statement:
--   Let $E$ be a real normed space, $\varphi:E\times\mathbb R\to E$ Frechet differentiable with derivative $D\varphi$, $L$-Lipschitz in $x$ for $s\in[0,1]$ with $L>0$, $x$ a solution of $\dot x=\varphi(x,s)$ on $[0,1]$, and $\|D\varphi(x(s),s)(\varphi(x(s),s),1)\|\le C$ on $[0,1]$. Then the ResNet $x_{n+1}=x_n+\frac1N\varphi(x_n,\frac nN)$, $x_0=x(0)$, satisfies $\|x_n-x(n/N)\|\le\frac{e^L-1}{2NL}C$ for $0\le n\le N$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, Proposition 1, proof in Appendix A.1

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem prop1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ → E} {Dφ : E × ℝ → E × ℝ →L[ℝ] E} {x : ℝ → E} {N : ℕ}
    {L C : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hLip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u v, ‖φ u s - φ v s‖ ≤ L * ‖u - v‖)
    (hφ : ∀ p : E × ℝ, HasFDerivAt (fun q : E × ℝ => φ q.1 q.2) (Dφ p) p)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (φ (x s) s) (Icc 0 1) s)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ‖Dφ (x s, s) (φ (x s) s, 1)‖ ≤ C) :
    ∀ n ≤ N, ‖euler φ (x 0) N n - x ((n : ℝ) / N)‖ ≤ (Real.exp L - 1) / (2 * N * L) * C := by sorry
end SanderAblinPeyre2022
