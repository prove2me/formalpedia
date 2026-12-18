-- Prove2me | Theorems.hex_b1.hex_95.Thm_CoupledMinMaxHardness_theorem_B_3
-- name    : CoupledMinMaxHardness.theorem_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:45.420106+00:00
-- url     : https://prove2.me/theorems/b195eff0-1336-5247-b67c-320f6583a909
-- title:
--   Theorem B.3 (corrected: max(√d, δ) for √d in ii) — two-way quantitative reduction between the QVI condition and LR-LocalMinMax
-- statement:
--   Let $f$ be $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$, $g_1,g_2$ constraint functions of the form (4) with values in $[-1,1]$, $L>0$, $\epsilon,\delta>0$, $\nu\ge0$ and $\delta<\sqrt{2\epsilon/L}$.
--   (i) Let $\alpha=\frac18\big(\sqrt{(G+\delta)^2+4(\epsilon-\frac L2\delta^2)}-(G+\delta)\big)^2$. Every $(x,y)\in[0,1]^{2d}$ with $g_i(x,y)\le\nu$ for $i\in\{1,2\}$ and $(\nabla_xf(x,y),-\nabla_yf(x,y))^\top(x'-x,y'-y)\ge-\alpha$ for all $(x',y')\in K_1^\nu(y)\times K_2^\nu(x)$ is an $(\epsilon,\delta,\nu)$-solution to LocalMinMax.
--   (ii) Every $(\epsilon,\delta,\nu)$-solution $(x,y)$ satisfies $g_i(x,y)\le\nu$ for $i\in\{1,2\}$ and $(\nabla_xf(x,y),-\nabla_yf(x,y))^\top(x'-x,y'-y)\ge-\max(\sqrt d,\delta)\,(3L\delta+2\epsilon/\delta)$ for all $(x',y')\in K_1^\nu(y)\times K_2^\nu(x)$; for $\delta\le\sqrt d$ this is the printed bound $-\sqrt d(3L\delta+2\epsilon/\delta)$.
--
--   Differences from the source:
--   - correction: ii) … ≥ −√d (3Lδ + 2ϵ/δ) → ii) … ≥ −max(√d, δ)(3Lδ + 2ϵ/δ); reason: the proof's rescaling x′ = x + δ(x″ − x)/∥x″ − x∥ (p. 32) leaves K₁^ν(y) when ∥x″ − x∥ < δ; counterexample for δ > √d: d = 1, f(x, y) = −x, no constraints, ϵ = 1, δ = 4, L = 1/1000 (local regime holds), (0, y) is a solution but the pairing at x′ = 1 is −1 < −0.512; for δ ≤ √d the statement is the printed one (DISPROOF.md)
--   - reading: Any (x, y) such that gᵢ(x, y) ≤ ν … → (x, y) ∈ [0,1]^d × [0,1]^d; reason: points of LocalMinMax lie in the cube (Problem 1)
-- source:
--   arXiv:2411.03248v3, Theorem B.3, p. 27 (proof pp. 31-33)

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem B.3** (Two-way reduction between QuasiVI and LR-LocalMinMax; Bernasconi, Castiglioni,
Celli and Farina, arXiv:2411.03248v3, Theorem B.3, p. 27, proved pp. 31-33), corrected in part ii).
"Consider a LR-LocalMinMax problem where f is G-Lipschitz and L-smooth. Then:
i) For any ϵ, δ > 0, and ν ≥ 0, define α = 1/8 (√((G + δ)² + 4(ϵ − L/2 δ²)) − (G + δ))². Any
(x, y) such that gᵢ(x, y) ≤ ν for i ∈ {1, 2} and
(∇ₓf(x, y), −∇_y f(x, y))ᵀ(x′ − x, y′ − y) ≥ −α for all (x′, y′) ∈ K₁^ν(y) × K₂^ν(x), is an
(ϵ, δ, ν)-solution to LR-LocalMinMax.
ii) Any (ϵ, δ, ν)-solution (x, y) to LR-LocalMinMax satisfies gᵢ(x, y) ≤ ν for i ∈ {1, 2} and
(∇ₓf(x, y), −∇_y f(x, y))ᵀ(x′ − x, y′ − y) ≥ −√d (3Lδ + 2ϵ/δ) for all
(x′, y′) ∈ K₁^ν(y) × K₂^ν(x)."

**Formalization Note** The LR-LocalMinMax instance: `L > 0`, `ϵ, δ > 0`, `ν ≥ 0`,
`δ < √(2ϵ/L)`, `g₁, g₂` of the form (4) with values in `[−1, 1]`; the points lie in `[0,1]^d`.
In ii) the factor `√d` is replaced by `max(√d, δ)`: for `δ > √d` the printed bound fails
(`d = 1`, `f(x, y) = −x`, no constraints, `ϵ = 1`, `δ = 4`, `L = 1/1000`: `(0, y)` is a solution
but the pairing with `x′ = 1` is `−1 < −0.512`); for `δ ≤ √d` it is the printed bound. -/
theorem theorem_B_3 {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ε δ ν : ℝ) (hL : 0 < L) (hε : 0 < ε) (hδ : 0 < δ) (hν : 0 ≤ ν)
    (hLR : LocalRegime ε δ L) :
    (∀ x ∈ cube d, ∀ y ∈ cube d, gval g1 x y ≤ ν → gval g2 x y ≤ ν →
      (∀ x' ∈ K1 g1 ν y, ∀ y' ∈ K2 g2 ν x,
        M.pseudoPair x y x' y' ≥
          -(1 / 8 * (Real.sqrt ((G + δ) ^ 2 + 4 * (ε - L / 2 * δ ^ 2)) - (G + δ)) ^ 2)) →
      IsLocalSol M g1 g2 ε δ ν x y) ∧
    (∀ x y : Fin d → ℝ, IsLocalSol M g1 g2 ε δ ν x y →
      gval g1 x y ≤ ν ∧ gval g2 x y ≤ ν ∧
      ∀ x' ∈ K1 g1 ν y, ∀ y' ∈ K2 g2 ν x,
        M.pseudoPair x y x' y' ≥ -(max (Real.sqrt d) δ * (3 * L * δ + 2 * ε / δ))) := by sorry

end CoupledMinMaxHardness
