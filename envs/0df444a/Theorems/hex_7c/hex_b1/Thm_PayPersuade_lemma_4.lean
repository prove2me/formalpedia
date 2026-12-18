-- Prove2me | Theorems.hex_7c.hex_b1.Thm_PayPersuade_lemma_4
-- name    : PayPersuade.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:51.826487+00:00
-- url     : https://prove2.me/theorems/7cb1ac27-1ac9-55cf-9adf-09b0876b94ab
-- title:
--   Lemma 4 — the rideshare payoff bound V(σ) ≤ Σ2c_iμ₀^i + χ(λ), with equality iff (E1)–(E4)
-- statement:
--   In the rideshare game, fix λ ∈ (0, k] and an obedient contract σ. Then V(σ) ≤ Σ_i 2c_iμ₀^i + χ(λ). Equality holds if and only if all four conditions hold. (E1) Almost surely, for every ride i, in period 0: 2μ^i ≤ a_i, with equality if c_i < λ, and a_i = 1 if c_i > λ. (E2) In every period τ ≥ 1, for every ride i, almost surely under the joint law of state and action: θ_i ≤ a_i, with equality if c_i < λ, and a_i = 1 if c_i > λ. (E3) Receiver's obedience constraint binds in period 0: almost surely, the payoff from obeying the period-0 recommendation equals the best deviation payoff. (E4) If λ < k, then T(σ) = 0.
--
--   Differences from the source:
--   - encoding: ride i, its experiment ρ_i(h), "θ_i = a_i" → rides indexed by Fin n (ride i+1 is index i); ρ_i(h) is the law of the posterior probability μ^i that ride i is good under ρ(h); states and actions in Fin n → Fin 2; reason: notation only
--   - encoding: Sender commits to a signal structure S : Θ → Δ(S) and Receiver best-responds; histories record signals and actions (pp. 7–9) → a contract is a Borel kernel giving, at every history, a joint law of (posterior, recommended action) whose posterior marginal is Bayes-plausible at the current prior, plus a Borel transfer rule into [0, C]; histories record posterior, recommendation, action, public signal and the public draw; reason: the paper itself adopts this belief-plus-recommendation representation (p. 7 and footnote 17); public draws are part of histories (footnote 9)
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 4, p. 37

import Definitions.hex_d4.hex_c6.Def_PayPersuade_Loyalty

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 4 (arXiv:2503.06007v6, p. 37). In the rideshare game, fix `λ ∈ (0, k]` and an obedient
contract `σ`. Then `V(σ) ≤ Σᵢ 2cᵢμ₀ⁱ + χ(λ)`, with equality if and only if (E1)–(E4) hold almost
surely for every ride. -/
theorem lemma_4 {n : ℕ} (E : Env (Rides n) (Rides n) Unit) (μ₀ : Belief (Rides n))
    (cost q : Fin n → ℝ) (hR : IsRideshare E μ₀ cost q) (lam : ℝ) (hlam : 0 < lam)
    (hlamk : lam ≤ E.k) (σ : Contract E μ₀) (hσ : Obedient σ (E.noInfoPenal μ₀)) :
    senValue σ (E.noInfoPenal μ₀) ≤ ∑ i, 2 * cost i * q i + tradeGains cost q E.δ lam ∧
      (senValue σ (E.noInfoPenal μ₀) = ∑ i, 2 * cost i * q i + tradeGains cost q E.δ lam ↔
        CondE1 cost lam σ ∧ CondE2 cost lam σ ∧ CondE3 σ ∧ CondE4 lam σ) := by sorry

end PayPersuade
