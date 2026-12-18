-- Prove2me | Theorems.hex_79.hex_91.Thm_ScreeningFrontiers_proposition_6
-- name    : ScreeningFrontiers.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:43.842873+00:00
-- url     : https://prove2.me/theorems/7991ab9f-1276-55f6-8dc4-898b47062ae9
-- title:
--   Proposition 6 — nonlinear taxes alone are optimal under conditions (a) or (b)
-- statement:
--   Optimal taxation with ordeals: payoff $l-\psi(l,y,t)-T$, IC and budget balance $E[T]\ge E$. Under (a) $\psi(l,y,t)-\psi(l,0,t)$ nonincreasing in $t$, or (b) $l-\psi(l,0,t)$ log-supermodular and $l-\psi(l,y,t)\ge0$ with $(l-\psi(l,y,t))/(l-\psi(l,0,t))$ nondecreasing in $t$ for $(l,y)\in X$, some optimal IC, budget-feasible mechanism uses only $X^\star=\{(l,0)\}_{l\in[\underline l,\overline l]}$, for every admissible type distribution and redistributive welfare weight.
--
--   Differences from the source:
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: welfare weights λ redistributive (weakly decreasing) → λ continuous, nonnegative, nonincreasing on [t̲,t̄]; reason: the main model's welfare weights (p. 11); no bound on E[λ] is needed in the taxation objective
--   - reading: (b) l − ψ(l,0,t) log-supermodular in (l,t); ratio nondecreasing → multiplicative forms over the incomes l appearing in X; reason: standard forms; the ratio is defined where l − ψ(l,0,t) > 0
--   - encoding: "X⋆ is an optimal menu" → some IC, budget-feasible mechanism with allocations in [l̲,l̄] × {0} maximizes the objective over all IC, budget-feasible mechanisms into X; reason: the taxation problem has no IR (p. 32)
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 6, p. 32

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_68.hex_87.Def_ScreeningFrontiers_Applications
import Definitions.hex_86.hex_03.Def_ScreeningFrontiers_Taxation

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 6** (arXiv:2602.20087v2, Proposition 6, p. 32). Suppose that either
(a) `ψ(l,y,t) − ψ(l,0,t)` is nonincreasing in `t`; or (b) `l − ψ(l,0,t)` is log-supermodular in
`(l,t)` and `l − ψ(l,y,t) ≥ 0` with `(l − ψ(l,y,t))/(l − ψ(l,0,t))` nondecreasing in `t` for all
`(l,y) ∈ X`. Then `X⋆ = {(l,0)}_{l ∈ [l̲, l̄]}` is an optimal menu.

Setting (Section 5.2, p. 32): payoff `l − ψ(l,y,t) − T`; allocations `(l,y)` in a compact
`X ⊆ ℝ²₊` with `[l̲, l̄] × {0} ⊆ X` and `ψ(l,0,t) ≤ ψ(l,y,t)`; `ψ` strictly decreasing in `t`;
`ψ(l,0,t)` strictly submodular in `(l,t)`, continuous in `l`, `ψ(0,0,t) = 0`; the main model's
regularity of `l − ψ(l,y,t)` and an admissible type distribution; welfare weights continuous,
nonnegative and nonincreasing; expenditure `E ≥ 0`. A mechanism is IC and budget-feasible
(`E[T] ≥ E`), with no IR constraint; "optimal menu" means some optimal mechanism uses only `X⋆`.
Log-supermodularity and the ratio monotonicity in (b) are stated multiplicatively. -/
theorem proposition_6 (tl th : ℝ) (X : Set (ℝ × ℝ)) (hX : IsCompact X)
    (hXnn : ∀ x ∈ X, 0 ≤ x.1 ∧ 0 ≤ x.2)
    (ll lh : ℝ) (hl : ll ≤ lh) (hX0 : ∀ l ∈ Icc ll lh, (l, (0 : ℝ)) ∈ X)
    (ψ : ℝ → ℝ → ℝ → ℝ)
    (hreg : IsRegularValueOn X tl th (fun x t => x.1 - ψ x.1 x.2 t))
    (hdec : ∀ x ∈ X, StrictAntiOn (ψ x.1 x.2) (Icc tl th))
    (hord : ∀ x ∈ X, ∀ t ∈ Icc tl th, ψ x.1 0 t ≤ ψ x.1 x.2 t)
    (hsub : ∀ l ∈ Icc ll lh, ∀ l' ∈ Icc ll lh, l < l' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
      ψ l' 0 t' + ψ l 0 t < ψ l' 0 t + ψ l 0 t')
    (hcontl : ∀ t ∈ Icc tl th, ContinuousOn (fun l => ψ l 0 t) (Icc ll lh))
    (hψ00 : ∀ t, ψ 0 0 t = 0)
    (E : ℝ) (hE : 0 ≤ E)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam_cont : ContinuousOn lam (Icc tl th))
    (hlam_nn : ∀ t ∈ Icc tl th, 0 ≤ lam t) (hlam_anti : AntitoneOn lam (Icc tl th))
    (hcond :
      (∀ x ∈ X, AntitoneOn (fun t => ψ x.1 x.2 t - ψ x.1 0 t) (Icc tl th)) ∨
      ((∀ x ∈ X, ∀ x' ∈ X, x.1 < x'.1 → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
          (x'.1 - ψ x'.1 0 t) * (x.1 - ψ x.1 0 t') ≤ (x'.1 - ψ x'.1 0 t') * (x.1 - ψ x.1 0 t)) ∧
        (∀ x ∈ X, ∀ t ∈ Icc tl th, 0 ≤ x.1 - ψ x.1 x.2 t) ∧
        (∀ x ∈ X, ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
          (x.1 - ψ x.1 x.2 t) * (x.1 - ψ x.1 0 t') ≤ (x.1 - ψ x.1 x.2 t') * (x.1 - ψ x.1 0 t)))) :
    ∃ m : Mech (ℝ × ℝ),
      TaxFeasible (fun x t => x.1 - ψ x.1 x.2 t) (Icc tl th) (Icc ll lh ×ˢ {0})
          (densityMeasure tl th f) E m ∧
        ∀ m' : Mech (ℝ × ℝ),
          TaxFeasible (fun x t => x.1 - ψ x.1 x.2 t) (Icc tl th) X (densityMeasure tl th f) E m' →
            taxObjective (fun x t => x.1 - ψ x.1 x.2 t) (densityMeasure tl th f) lam m' ≤
              taxObjective (fun x t => x.1 - ψ x.1 x.2 t) (densityMeasure tl th f) lam m := by sorry

end ScreeningFrontiers
