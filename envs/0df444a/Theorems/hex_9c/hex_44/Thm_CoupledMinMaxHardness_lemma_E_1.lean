-- Prove2me | Theorems.hex_9c.hex_44.Thm_CoupledMinMaxHardness_lemma_E_1
-- name    : CoupledMinMaxHardness.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:04.625481+00:00
-- url     : https://prove2.me/theorems/9c442933-2415-51a8-be9c-cc17d2400689
-- title:
--   Lemma E.1 — f(x, y) = (x − y)ᵀ(Dx + c) is 5√d-Lipschitz and 7-smooth on [0,1]^{2d} when ∥D∥₁, ∥D∥∞ ≤ 1
-- statement:
--   Let $D\in[-1,1]^{d\times d}$ with $\|D\|_1\le1$, $\|D\|_\infty\le1$, and $c\in[-1,1]^d$, and let $f(x,y)=(x-y)^\top(Dx+c)$, with $\nabla_xf=Dx+c+D^\top(x-y)$ and $\nabla_yf=-(Dx+c)$. Then $f$ is $5\sqrt d$-Lipschitz and $7$-smooth on $[0,1]^{2d}$ (Euclidean norms), and these fields are its gradient.
--
--   Differences from the source:
--   - encoding: f is G-Lipschitz and L-smooth with G = 5√d, L = 7 → MMFun.Promise (5√d) 7 for f with the displayed gradient fields: Lipschitz, smooth, and the fields are the derivative of f on the cube; reason: smoothness is a property of ∇f, which the proof writes out (p. 46)
-- source:
--   arXiv:2411.03248v3, Lemma E.1, p. 46

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-- **Lemma E.1** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma E.1,
p. 46). "The function f is G-Lipschitz and L-smooth with G = 5√d and L = 7."

Here (p. 46) `f(x, y) = (x − y)ᵀ(Dx + c)` for a LinVI instance `D ∈ [−1,1]^{d×d}`, `c ∈ [−1,1]^d`
with `∥D∥₁ ≤ 1` and `∥D∥∞ ≤ 1`; its gradient is `∇ₓf = Dx + c + Dᵀ(x − y)`, `∇_y f = −(Dx + c)`.

**Formalization Note** The conclusion is the promise `Promise (5√d) 7`: `f` is `5√d`-Lipschitz and
`7`-smooth on `[0,1]^{2d}` (Euclidean), and the displayed fields are its gradient. -/
theorem lemma_E_1 {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hD : ∀ i j, D i j ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    ({ f := fun x y => dot (x - y) (D *ᵥ x + c)
       gx := fun x y => D *ᵥ x + c + Dᵀ *ᵥ (x - y)
       gy := fun x _ => -(D *ᵥ x + c) } : MMFun d).Promise (5 * Real.sqrt d) 7 := by sorry

end CoupledMinMaxHardness
