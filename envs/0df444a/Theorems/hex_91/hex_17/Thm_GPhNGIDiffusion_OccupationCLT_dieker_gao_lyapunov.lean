-- Prove2me | Theorems.hex_91.hex_17.Thm_GPhNGIDiffusion_OccupationCLT_dieker_gao_lyapunov
-- name    : GPhNGIDiffusion.OccupationCLT.dieker_gao_lyapunov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:54:28.537574+00:00
-- url     : https://prove2.me/theorems/911706d1-8b29-5d91-8756-c30f50559f47
-- title:
--   Dieker–Gao Lyapunov function: $\mathcal A V\le -c_1V+\breve c_1$
-- statement:
--   The limiting diffusion of the $G/Ph/n+GI$ queue admits a quadratic-type Lyapunov function.
--
--   Let $g(y)=-\beta p-Ry+(R-\alpha I)p\,(e'y)^+$ be the drift of (1.1), with $R=(I-P')\,\mathrm{diag}(v)$ and $\alpha>0$, and let $\mathcal A$ be the generator (1.4). There exist a function $V\in C^2(\mathbb R^d)$ and constants $\hat c_1>0$, $\hat C_1$, $\hat C_2$, $C$, $c_1>0$ and $\breve c_1\ge0$ such that, for all $y\in\mathbb R^d$:
--
--   1. $V$ is comparable to $|y|^2$:
--   $$\hat c_1|y|^2\le V(y)\le \hat C_1|y|^2+\hat C_2;$$
--   2. its gradient grows at most linearly:
--   $$|\nabla V(y)|\le C(1+|y|);$$
--   3. it satisfies the Lyapunov drift condition
--   $$\mathcal A V(y)\le -c_1V(y)+\breve c_1.$$
--
--   In the paper $V$ is the shifted Dieker–Gao function
--   $$V(y)=(e'y)^2+\kappa\,[y-p\phi(e'y)]'\tilde Q\,[y-p\phi(e'y)]+\hat c_2.$$
--   Here $\tilde Q$ is a common quadratic Lyapunov matrix for $-R$ and $-(I-pe')R$ (Dieker–Gao, Theorem 1), and $\phi$ is a $C^2$ smoothing of $z\mapsto z^+$. The three properties are (e:BV), (e:NV) and (e:AV) of Appendix A. They drive all uniform moment bounds and the exponential ergodicity of the diffusion.
--
--   **Formalization Note** $\nabla V(y)$ is the Fréchet derivative `fderiv ℝ V y` with its operator norm. $\mathcal A$ is `Model.gen`.
-- source:
--   Jin, Pang, Xu, Xu (2022), arXiv:2209.07361v1, Appendix A, (A.4)–(A.9): (e:Lypfun), (e:BV), (e:NV), (e:AV); based on Dieker & Gao (2013), Ann. Appl. Probab. 23(4), Theorem 1 and proof of Theorem 3, Eq. (5.24)

import Mathlib
import Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
open MeasureTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem dieker_gao_lyapunov {d : ℕ} (M : Model d) :
    ∃ V : E d → ℝ, ContDiff ℝ 2 V ∧
      ∃ a A Bc C c₁ k : ℝ, 0 < a ∧ 0 < c₁ ∧ 0 ≤ k ∧
        (∀ y, a * ‖y‖ ^ 2 ≤ V y ∧ V y ≤ A * ‖y‖ ^ 2 + Bc) ∧
        (∀ y, ‖fderiv ℝ V y‖ ≤ C * (1 + ‖y‖)) ∧
        ∀ y, M.gen V y ≤ -c₁ * V y + k := by sorry

end GPhNGIDiffusion.OccupationCLT
