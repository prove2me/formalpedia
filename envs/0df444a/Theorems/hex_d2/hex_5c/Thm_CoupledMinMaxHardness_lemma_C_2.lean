-- Prove2me | Theorems.hex_d2.hex_5c.Thm_CoupledMinMaxHardness_lemma_C_2
-- name    : CoupledMinMaxHardness.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:14.715801+00:00
-- url     : https://prove2.me/theorems/d25c7b94-7aae-5d41-a35b-e6f0dc765bdd
-- title:
--   Lemma C.2 — a β-approximate VI for one player bounds that player's squared projection residual by β
-- statement:
--   Let $f$ be $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$, and let $g_1,g_2$ be constraint functions of the form (4) with values in $[-1,1]$. Let $(x,y)\in K_1^\nu(y)\times K_2^\nu(x)$ and $\beta\ge0$. If $\nabla_xf(x,y)^\top(x'-x)\ge-\beta$ for all $x'\in K_1^\nu(y)$, then $\|x-\Pi_{K_1^\nu(y)}(x-\nabla_xf(x,y))\|^2\le\beta$. If $-\nabla_yf(x,y)^\top(y'-y)\ge-\beta$ for all $y'\in K_2^\nu(x)$, then $\|y-\Pi_{K_2^\nu(x)}(y+\nabla_yf(x,y))\|^2\le\beta$.
--
--   Differences from the source:
--   - generalization: relaxed slices K₁^ν(y), K₂^ν(x) with ν ≥ 0 (p. 9) → ν any real number; reason: the proof (p. 30) uses only that the slices are closed convex sets containing x and y, which holds for every ν; ν ≥ 0 is a special case
-- source:
--   arXiv:2411.03248v3, Lemma C.2, p. 30

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma C.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma C.2,
p. 30). "Consider a pair (x, y) ∈ K₁^ν(y) × K₂^ν(x) and a β ≥ 0. If ∇ₓf(x, y)ᵀ(x′ − x) ≥ −β for
all x′ ∈ K₁^ν(y) then: ∥x − Π_{K₁^ν(y)}(x − ∇ₓf(x, y))∥² ≤ β. Similarly, if
−∇_y f(x, y)ᵀ(y′ − y) ≥ −β for all y′ ∈ K₂^ν(x) then: ∥y − Π_{K₂^ν(x)}(y + ∇_y f(x, y))∥² ≤ β."

**Formalization Note** The setting is a LocalMinMax/GDAFixedPoint instance: `f` is `G`-Lipschitz
and `L`-smooth with gradient `(∇ₓf, ∇_y f)`, and `g₁, g₂` are constraint functions of the form (4)
with values in `[−1, 1]`. `Π` is the Euclidean projection onto the closed convex slice. -/
theorem lemma_C_2 {d : ℕ} (M : MMFun d) (G L : ℝ) (hM : M.Promise G L)
    (g1 g2 : List (BPiece d)) (hg1 : ConstraintOK g1) (hg2 : ConstraintOK g2)
    (ν β : ℝ) (x y : Fin d → ℝ) (hx : x ∈ K1 g1 ν y) (hy : y ∈ K2 g2 ν x) (hβ : 0 ≤ β) :
    ((∀ x' ∈ K1 g1 ν y, dot (M.gx x y) (x' - x) ≥ -β) →
      nrm (x - proj (K1 g1 ν y) (x - M.gx x y)) ^ 2 ≤ β) ∧
    ((∀ y' ∈ K2 g2 ν x, -dot (M.gy x y) (y' - y) ≥ -β) →
      nrm (y - proj (K2 g2 ν x) (y + M.gy x y)) ^ 2 ≤ β) := by sorry

end CoupledMinMaxHardness
