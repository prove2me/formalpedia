-- Prove2me | Theorems.hex_a0.hex_ef.Thm_RobustTrust_lemma_2
-- name    : RobustTrust.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:41.688569+00:00
-- url     : https://prove2.me/theorems/a0eff3f2-1154-5ba5-a5af-72c2aee81756
-- title:
--   Lemma 2 — W is compact and convex; strategies correspond to measurable payoff maps
-- statement:
--   For an admissible decision problem: the set $W$ of feasible payoff profiles is compact and convex; every strategy $\sigma$ induces a measurable payoff map $g_\sigma(m)=w(\hat\sigma(m))$ with values in $W$; conversely every measurable $g:\Delta(\Omega)\to W$ is implemented by a strategy $\sigma$ with $w(\hat\sigma(m))=g(m)$ for every message $m$.
--
--   Differences from the source:
--   - encoding: A a compact metric set; all functions measurable (fn. 6); u uniformly integrably bounded (fn. 7) → A nonempty; u jointly measurable in (a, θ) for each ω; θ ↦ sup_a |u(a, ω, θ)| integrable (Integrable includes a.e. measurability); reason: the agent must be able to choose an action; footnote 6 requires every function to be measurable
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Lemma 2, p. 43 (PDF 44)

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

/-- Lemma 2 (arXiv:2602.09490v3, Lemma 2, p. 43 (PDF 44)). The set `W` of feasible payoff
profiles is compact and convex. Every strategy `σ ∼ (σ̂(m))` induces a measurable payoff mapping
`g_σ : ∆(Ω) → W`, `g_σ(m) = w(σ̂(m))`. Conversely, every measurable mapping `g : ∆(Ω) → W` is
implemented by a strategy `σ` with `w(σ̂(m)) = g(m)` for every `m ∈ ∆(Ω)`. -/
theorem lemma_2 {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    IsCompact (feasibleProfiles D) ∧ Convex ℝ (feasibleProfiles D) ∧
      (∀ σ : AgentStrat D, IsProfileMap D (stratProfile D σ)) ∧
      ∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
        ∃ σ : AgentStrat D, ∀ m, stratProfile D σ m = g m := by sorry

end RobustTrust
