-- Prove2me | Theorems.hex_59.hex_f5.Thm_CoupledMinMaxHardness_theorem_C_3
-- name    : CoupledMinMaxHardness.theorem_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:27.91749+00:00
-- url     : https://prove2.me/theorems/59f51e79-0700-5088-ba3e-84eac59ca741
-- title:
--   Theorem C.3 — on jointly convex constraints, a (β²/2)-approximate VI solution is a β-approximate GDA fixed point
-- statement:
--   Consider a GDAFixedPoint-JC setting: $f$ is $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$, and $g_1=g_2=g$ is a maximum of affine pieces with values in $[-1,1]$, $K=\{(x,y)\in[0,1]^{2d}:g(x,y)\le0\}$, $\nu=0$. Let $\beta\ge0$. Every $(x,y)\in K$ with $(\nabla_xf(x,y),-\nabla_yf(x,y))^\top(x'-x,y'-y)\ge-\beta^2/2$ for all $(x',y')\in K$ satisfies $\|(x,y)-F^0_{GDA}(x,y)\|\le\beta$.
--
--   Differences from the source:
--   - reading: a β-fixed point, β unrestricted → β ≥ 0; reason: a fixed-point tolerance is nonnegative (GDAFixedPoint takes α ∈ ℝ₊); for β < 0 the conclusion ∥·∥ ≤ β is impossible
-- source:
--   arXiv:2411.03248v3, Theorem C.3, p. 30

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem C.3** (From VIs to GDAFixedPoint-JC; Bernasconi, Castiglioni, Celli and Farina,
arXiv:2411.03248v3, Theorem C.3, p. 30). "Consider an instance of GDAFixedPoint-JC with jointly
convex constraints K := {x, y ∈ [0, 1]^d : g(x, y) ≤ 0}. Then, any (x, y) ∈ K such that
(∇ₓf(x, y), −∇_y f(x, y))ᵀ(x′ − x, y′ − y) ≥ −β²/2, for all (x′, y′) ∈ K, is a β-fixed point of
GDAFixedPoint."

**Formalization Note** The instance data are a `G`-Lipschitz, `L`-smooth `f` with gradient
`(∇ₓf, ∇_y f)` and jointly convex constraints `g₁ = g₂ = g` (a maximum of affine pieces, values in
`[−1, 1]`), `ν = 0`. A β-fixed point means `∥(x, y) − F⁰_GDA(x, y)∥ ≤ β`; the tolerance is
nonnegative, `β ≥ 0`. -/
theorem theorem_C_3 {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g : List (BPiece d)) (hg : ConstraintOK g) (hJC : IsJointlyConvex g g)
    (β : ℝ) (hβ : 0 ≤ β) (x y : Fin d → ℝ) (hxy : (x, y) ∈ JointSet g)
    (hVI : ∀ p ∈ JointSet g, M.pseudoPair x y p.1 p.2 ≥ -(β ^ 2 / 2)) :
    gdaResidual M g g 0 x y ≤ β := by sorry

end CoupledMinMaxHardness
