-- Prove2me | Theorems.hex_87.hex_c4.Thm_QDriftConc_proposition_3_1
-- name    : QDriftConc.proposition_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:06.333659+00:00
-- url     : https://prove2.me/theorems/87c464bb-9903-5a8a-85b3-8ebf8a07583e
-- title:
--   Proposition 3.1 — uniform smoothness of $L_q(\ell_2)$ with constant $q-1$
-- statement:
--   Let $x,y$ be random vectors in $\mathbb C^d$ on a probability space with $\mathbb E\|x\|^q<\infty$, $\mathbb E\|y\|^q<\infty$ and $\mathbb E[y\mid x]=0$. For every real $q\ge2$,
--   $$\big(\mathbb E\|x+y\|_{\ell_2}^q\big)^{2/q}\le\big(\mathbb E\|x\|_{\ell_2}^q\big)^{2/q}+(q-1)\big(\mathbb E\|y\|_{\ell_2}^q\big)^{2/q}.$$
--
--   Differences from the source:
--   - encoding: E∥x∥^q, E∥y∥^q (possibly infinite) → hypotheses that ‖x‖^q and ‖y‖^q are integrable, x and y measurable; reason: if a moment is infinite the right side is +∞ and nothing is claimed; Bochner integrals would otherwise default to 0
--   - encoding: E[y | x] = 0 → the conditional expectation of each coordinate of y given σ(x) vanishes a.s.; reason: the definition of E[y | x] for a vector
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.1 (p. 15)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.1** (uniform smoothness, p. 15). Let `x, y` be random vectors in `ℂ^d` with
finite `q`-th moments and `E[y | x] = 0`. For every real `q ≥ 2`,
`(E‖x + y‖^q)^{2/q} ≤ (E‖x‖^q)^{2/q} + (q − 1)(E‖y‖^q)^{2/q}` (Euclidean norm). -/
theorem proposition_3_1 {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : Ω → Fin d → ℂ) (hx : Measurable x) (hy : Measurable y)
    (q : ℝ) (hq : 2 ≤ q) (hxq : Integrable (fun ω => vnorm (x ω) ^ q) μ)
    (hyq : Integrable (fun ω => vnorm (y ω) ^ q) μ)
    (hcond : ∀ i, μ[fun ω => y ω i | MeasurableSpace.comap x inferInstance] =ᵐ[μ] 0) :
    (∫ ω, vnorm (x ω + y ω) ^ q ∂μ) ^ (2 / q) ≤
      (∫ ω, vnorm (x ω) ^ q ∂μ) ^ (2 / q) + (q - 1) * (∫ ω, vnorm (y ω) ^ q ∂μ) ^ (2 / q) := by sorry

end QDriftConc
