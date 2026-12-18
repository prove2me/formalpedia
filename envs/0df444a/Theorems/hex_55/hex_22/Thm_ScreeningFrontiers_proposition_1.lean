-- Prove2me | Theorems.hex_55.hex_22.Thm_ScreeningFrontiers_proposition_1
-- name    : ScreeningFrontiers.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:53.099633+00:00
-- url     : https://prove2.me/theorems/55223db0-0489-5338-ac60-63edab92d1ec
-- title:
--   Proposition 1 — no distortion of the log-submodular dimension: {(1,x₂)} is optimal
-- statement:
--   Let $X=[0,1]^2$ (with $\emptyset$) and $v=w$ satisfy the main model's standing assumptions and $w>0$, be strictly increasing in $(x_1,x_2)$, log-submodular in $(x_1,t)$ and strictly log-supermodular in $(x_2,t)$. Then for every admissible type distribution and redistributive welfare weight, $\{(1,x_2)\}_{x_2\in[0,1]}$ (with $\emptyset$) is an optimal menu.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: X = [0,1]² augmented with ∅ → (ℝ × ℝ) ⊕ Unit with allocation set inl([0,1]²) ∪ {∅}, v(∅,·) = 0; reason: same objects
--   - reading: log-modularity of v → multiplicative form v(x',t')v(x,t) ≷ v(x',t)v(x,t') with v > 0 on [0,1]² × T; reason: positivity is the standing assumption for elasticity comparisons (p. 12); for positive v the forms are equivalent
--   - reading: the main model's standing assumptions → w continuous, C¹ in t with continuous derivative, strictly increasing in t on [0,1]² × [t̲,t̄]; reason: Section 2, p. 10
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 1, p. 15

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_68.hex_87.Def_ScreeningFrontiers_Applications

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 1** (arXiv:2602.20087v2, Proposition 1, p. 15). Suppose `X = [0,1]²`,
`v(x₁,x₂,t)` is strictly increasing in `(x₁,x₂)`, log-submodular in `(x₁,t)`, and strictly
log-supermodular in `(x₂,t)`. Then `{(1,x₂)}_{x₂ ∈ [0,1]}` is an optimal menu.

The allocation space is `[0,1]²` augmented with the outside option (`(ℝ × ℝ) ⊕ Unit`), with the
main model's standing assumptions on `w = v` on `[0,1]² × [t̲,t̄]` (continuity, `C¹` in `t`, strictly
increasing in `t`, and positive, p. 12). Log-modularity is stated multiplicatively. "Optimal" is
for every admissible type distribution and redistributive welfare weight. -/
theorem proposition_1 (tl th : ℝ) (w : ℝ → ℝ → ℝ → ℝ)
    (hreg : IsRegularValueOn (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) tl th (fun x t => w x.1 x.2 t))
    (hinc_t : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, StrictMonoOn (w x.1 x.2) (Icc tl th))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t ∈ Icc tl th, 0 < w x.1 x.2 t)
    (hinc_x : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      x ≤ y → x ≠ y → ∀ t ∈ Icc tl th, w x.1 x.2 t < w y.1 y.2 t)
    (hlsub : ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₁' ∈ Icc (0 : ℝ) 1, x₁ < x₁' →
      ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        w x₁' x₂ t' * w x₁ x₂ t ≤ w x₁' x₂ t * w x₁ x₂ t')
    (hlsup : ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1, ∀ x₂' ∈ Icc (0 : ℝ) 1, x₂ < x₂' →
      ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        w x₁ x₂ t * w x₁ x₂' t' > w x₁ x₂' t * w x₁ x₂ t')
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalMenu (withOutside (fun x t => w x.1 x.2 t)) (Icc tl th)
      (insert outsideOpt (Sum.inl '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))
      (densityMeasure tl th f) lam
      (insert outsideOpt (Sum.inl '' ({1} ×ˢ Icc (0 : ℝ) 1))) := by sorry

end ScreeningFrontiers
