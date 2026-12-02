-- Prove2me | Theorems.hex_cf.hex_b6.Thm_UnitaryProducts_Paper_walk_constant_limit
-- name    : UnitaryProducts.Paper.walk_constant_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:27:44.499163+00:00
-- url     : https://prove2.me/theorems/cfb65478-f98e-5ef0-a686-9807e8d3603f
-- title:
--   Paper: walk constant limit
-- statement:
--   The closed forms and asymptotics the last paragraph of the proof of the walk comparison uses,
--   and the
--   order of the larger constant `walkConstant`: $(\frac18 + c_2 + \mathcal N(w))S^2 + \eta$ times
--   $\vartheta^3$ tends to $5\pi + 4$ as $\vartheta \to 0^+$. With $w = 2\pi - \vartheta$:
--   * (eq:N-def) and its derivative on $(0, 2\pi)$:
--     $\mathcal N(x) = (1 - (x/2)\cot(x/2))/x^2$ and
--     $\mathcal N'(x) = -2/x^3 + \cot(x/2)/(2x^2) + 1/(4x\sin^2(x/2))$;
--   * the mean slope $\int_0^1\mathcal N'(tw)\,dt = (\mathcal N(w) - 1/12)/w$ for $0 < w < 2\pi$;
--   * $\vartheta S \to 2\pi$, $\kappa \to \pi/2$, $\vartheta\mathcal N(w) \to 1/(2\pi)$,
--     $\vartheta^2\mathcal N'(w) \to 1/(2\pi)$,
--     $\vartheta\int_0^1\mathcal N'(tw)\,dt \to 1/(4\pi^2)$, and
--     $\vartheta c_2 \to 1/(2\pi)$ for $c_2 = \mathcal N(w) - \mathcal N(w/2)/2 + 1/24$ of Theorem 4.2,
--     as $\mathcal N(w/2)$ stays bounded;
--   * `walkConstant ϑ`$\cdot\vartheta^3 \to 0 + 4\pi + \pi + 4$, from its four terms $S^2/8$,
--     $(c_2 + \mathcal N(w))S^2$, $2\kappa S\mathcal N'(w)$, and $4S^2\int_0^1\mathcal N'(tw)\,dt$
--     (`walk_constant_chord_limit` gives the limit for $c_3$ in the walk comparison).
--
--   Reading the statement against the paper: `N` is the partial-fraction series, equal to (eq:N-def) on
--   $[0, 2\pi)$ (`periodicCorrector_N_trig`), so `deriv N` is $\mathcal N'$ there; `S x` is
--   the paper's $g(x)=(x/2)/\sin(x/2)$, with $g(0)=1$, so `S (2*π-ϑ)` is $S$ and `S ((2*π-ϑ)/2)` is
--   $\kappa$;
--   `𝓝[>] 0` is the limit $\vartheta \to 0^+$; and `walkConstant ϑ` is the larger constant, whose
--   value in these terms is the second conjunct of `unit_step_walk_comparison_max`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L331-L404
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/SharpComparison.lean#L331-L404

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.Dressed UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.walk_constant_limit :
    let N : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2/(4*π^2*(n:ℝ)^2-x^2)
    let S : ℝ → ℝ := fun x ↦ if x=0 then 1 else (x/2)/Real.sin (x/2)
    (∀ x : ℝ, 0 < x → x < 2*π → N x = (1-(x/2)*Real.cot (x/2))/x^2 ∧
      deriv N x = -2/x^3+Real.cot (x/2)/(2*x^2)+1/(4*x*Real.sin (x/2)^2)) ∧
    (∀ w : ℝ, 0 < w → w < 2*π → ∫ t in (0:ℝ)..1, deriv N (t*w) = (N w-1/12)/w) ∧
    Tendsto (fun ϑ ↦ ϑ*S (2*π-ϑ)) (𝓝[>] 0) (𝓝 (2*π)) ∧
    Tendsto (fun ϑ ↦ S ((2*π-ϑ)/2)) (𝓝[>] 0) (𝓝 (π/2)) ∧
    Tendsto (fun ϑ ↦ ϑ*N (2*π-ϑ)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ ϑ^2*deriv N (2*π-ϑ)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ ϑ*∫ t in (0:ℝ)..1, deriv N (t*(2*π-ϑ))) (𝓝[>] 0) (𝓝 (1/(4*π^2))) ∧
    Tendsto (fun ϑ ↦ ϑ*(N (2*π-ϑ)-N ((2*π-ϑ)/2)/2+1/24)) (𝓝[>] 0) (𝓝 (1/(2*π))) ∧
    Tendsto (fun ϑ ↦ walkConstant ϑ*ϑ^3) (𝓝[>] 0) (𝓝 (5*π+4)) := by sorry
