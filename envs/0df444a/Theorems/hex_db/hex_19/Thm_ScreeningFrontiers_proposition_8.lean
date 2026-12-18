-- Prove2me | Theorems.hex_db.hex_19.Thm_ScreeningFrontiers_proposition_8
-- name    : ScreeningFrontiers.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:00.687481+00:00
-- url     : https://prove2.me/theorems/db199f63-ec60-56aa-9995-2187ce2f72d8
-- title:
--   Proposition 8 — full information or truth-or-noise menus in symmetric environments
-- statement:
--   Selling information with a uniform prior on finite $\Omega$ and symmetric convex $u(\cdot,t)$, $u(\mu_0,t)=0$, vertically ordered types. If $u(\cdot,t)$ is increasingly concave in $t$, the menu {full information, no information} is optimal; if strictly increasingly convex, the truth-or-noise menu $\{\gamma_\alpha\}_{\alpha\in[0,1]}$ is optimal; each for every admissible type distribution and redistributive welfare weight.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: the main model's regularity of v(γ,t) → u continuous on beliefs × types and differentiable in t with continuous derivative; reason: inherited by v(γ,t) = ∫ u dγ (p. 10)
--   - reading: g nondecreasing concave (strictly convex) with u(·,t′) = g ∘ u(·,t) → g monotone and concave (strictly convex) on the range of u(·,t); reason: only values of u(·,t) are composed with g
--   - encoding: selling full information → the menu {γ⋆, δ_{µ₀}}; reason: no information has value 0 and is ∅
--   - encoding: finite Ω → a nonempty Fintype with decidable equality; beliefs in stdSimplex; reason: same objects
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 8, p. 39

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_51.hex_fd.Def_ScreeningFrontiers_SellingInformation

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 8** (arXiv:2602.20087v2, Proposition 8, p. 39). Consider a symmetric environment.
If `u(·,t)` is increasingly concave in `t`, then selling full information is optimal. If `u(·,t)` is
strictly increasingly convex in `t`, then selling truth-or-noise experiments `{γ_α}_{α ∈ [0,1]}` is
optimal.

Setting (Section 5.4, p. 38): finite state space `Ω`, uniform prior, allocations = Bayes-plausible
posterior distributions, value `v(γ,t) = ∫ u(µ,t) dγ(µ) − u(µ₀,t)`; the menu of full information
contains the no-information experiment `γ₀ = δ_{µ₀}` (value `0`, the outside option). "Optimal" is
for every admissible type distribution and redistributive welfare weight. -/
theorem proposition_8 {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (tl th : ℝ) (u : (Ω → ℝ) → ℝ → ℝ) (hset : IsSymmetricInfoSetting tl th u) :
    (IncreasinglyConcave tl th u →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalMenu (infoValue u) (Icc tl th) experiments (densityMeasure tl th f) lam
            {fullInformation, noInformation}) ∧
    (StrictlyIncreasinglyConvex tl th u →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalMenu (infoValue u) (Icc tl th) experiments (densityMeasure tl th f) lam
            (truthOrNoise '' Icc 0 1)) := by sorry

end ScreeningFrontiers
