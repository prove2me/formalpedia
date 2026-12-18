-- Prove2me | Theorems.hex_d0.hex_ca.Thm_CoupledMinMaxHardness_proposition_B_5
-- name    : CoupledMinMaxHardness.proposition_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:47.084926+00:00
-- url     : https://prove2.me/theorems/d0ca7f98-7c15-567a-9d4f-fd3cda9e0e2a
-- title:
--   Proposition B.5 (corrected: max(√d, δ)/δ for √d/δ) — convexity of f(·, y) globalizes the minimizer's local guarantee
-- statement:
--   Let $f$ be $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$, $g_1,g_2$ constraint functions of the form (4) with values in $[-1,1]$, and $\delta>0$. If $(x^\star,y^\star)$ is an $(\epsilon,\delta,\nu)$-solution to LocalMinMax and $f(\cdot,y)$ is convex on $[0,1]^d$ for every $y\in[0,1]^d$, then $f(x^\star,y^\star)\le f(x',y^\star)+\epsilon\max(\sqrt d,\delta)/\delta$ for all $x'\in K_1^\nu(y^\star)$; for $\delta\le\sqrt d$ this is the printed $\epsilon\sqrt d/\delta$.
--
--   Differences from the source:
--   - correction: f(x⋆, y⋆) ≤ f(x′, y⋆) + ϵ√d/δ → f(x⋆, y⋆) ≤ f(x′, y⋆) + ϵ max(√d, δ)/δ; reason: the proof's point x″ = x⋆ + (δ/√d)(x′ − x⋆) (p. 43) is an extrapolation outside K₁^ν(y⋆) when δ > √d; counterexample: d = 1, f(x, y) = −x, no constraints, ϵ = 1, δ = 4, x⋆ = 0 is a solution but f(0) ≤ f(1) + 1/4 fails; for δ ≤ √d it is the printed bound (DISPROOF.md)
--   - reading: δ unrestricted → δ > 0; reason: LocalMinMax takes δ ∈ ℝ₊; the bound divides by δ
--   - generalization: ϵ, ν ∈ ℝ₊ (Problem 1, p. 10) → ϵ, ν any real numbers; reason: the proof (pp. 43-44) uses only the solution property and the convexity of K₁^ν(y⋆), valid for every ν; for ϵ < 0 there is no solution; ϵ, ν ≥ 0 is a special case
-- source:
--   arXiv:2411.03248v3, Proposition B.5, p. 27 (proof pp. 43-44)

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Proposition B.5** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3,
Proposition B.5, p. 27, proved pp. 43-44), corrected. "For any (x⋆, y⋆) which is an
(ϵ, δ, ν)-solution to LocalMinMax, if the function f(·, y) is convex for any y ∈ [0, 1]^d, then
f(x⋆, y⋆) ≤ f(x′, y⋆) + ϵ√d/δ ∀x′ ∈ K₁^ν(y⋆)."

**Formalization Note** The LocalMinMax instance: `f` `G`-Lipschitz and `L`-smooth with gradient
`(∇ₓf, ∇_y f)`, `g₁, g₂` of the form (4) with values in `[−1, 1]`, `δ > 0`. The factor `√d/δ` is
replaced by `max(√d, δ)/δ`: for `δ > √d` the printed bound fails (`d = 1`, `f(x, y) = −x`, no
constraints, `ϵ = 1`, `δ = 4`: `x⋆ = 0` is a solution, but `f(0) ≤ f(1) + 1/4` is false); for
`δ ≤ √d` it is the printed bound. -/
theorem proposition_B_5 {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ε δ ν : ℝ) (hδ : 0 < δ) (x y : Fin d → ℝ) (hsol : IsLocalSol M g1 g2 ε δ ν x y)
    (hconv : ∀ y' ∈ cube d, ConvexOn ℝ (cube d) (fun x' => M.f x' y')) :
    ∀ x' ∈ K1 g1 ν y, M.f x y ≤ M.f x' y + ε * max (Real.sqrt d) δ / δ := by sorry

end CoupledMinMaxHardness
