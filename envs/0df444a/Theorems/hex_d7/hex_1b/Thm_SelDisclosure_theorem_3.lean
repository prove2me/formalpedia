-- Prove2me | Theorems.hex_d7.hex_1b.Thm_SelDisclosure_theorem_3
-- name    : SelDisclosure.theorem_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:39.628725+00:00
-- url     : https://prove2.me/theorems/d71b6f60-a57d-5d72-b74e-c1b8e1812b97
-- title:
--   Theorem 3 — existence and essential uniqueness of the imitation equilibrium (corrected: support clause for imitators)
-- statement:
--   **Theorem 3 (Existence and uniqueness).** In the main-text model (state-independent data-mass density $g$, continuous, supported on $[0,1]$, $g(1)=0$, infinitely left-differentiable) there exists an essentially unique imitation equilibrium, implemented by the burden of proof $\hat\mu_k(u)=\min\{\mu:\hat u_k(\mu)\ge u\}$, with outcome $\hat{\mathbf u}$ such that
--   1. $\hat u_j(\mu)$ is continuous and weakly increasing in $\mu\in[0,1]$ for all $j$;
--   2. every type $\mu f_j$ with $\theta_j<\hat u_j(\mu)$ sends, with probability one, a message $\mu'f_k$ with $\mu'=\hat\mu_k(\hat u_k(\mu/r_j(k)))$ and $\theta_k\in A_j(\mu)$.
--
--   Essential uniqueness: any two imitation equilibria have the same outcome $\hat u_j(\mu)$ ($\mu\in[0,1]$, all $j$) and the same posterior mean at almost every message that is on path in both.
--
--   Differences from the source:
--   - correction: Theorem 3/15 part 2: σ*(μ f_j) is supported on {μ' f_k : μ' = μ̂_k(û_k(μ/r_j(k))), θ_k ∈ A_j(μ)} for every type μ f_j → the support property for every masquerading type (θ_j < û_j(μ)); types with û_j(μ) ≤ θ_j report μ f_j with probability one by Definition 2.1(b), built into `IsImitationEq`; reason: as printed the clause is false for truthful types: A_J(μ) = ∅ (no k > J), and no probability measure is supported on ∅; Definition 2.1(b) (PDF 8) and Appendix A (PDF 30: σ(μ̂_k(u) f_k | μ̂_k(u) f_k) = 1) show the clause describes imitators; excluded cases: none (truthful types are covered by Definition 2.1(b))
--   - reading: essentially unique (footnote 12: β* is uniquely determined, σ* up to payoff-irrelevant mixing probabilities) → any two imitation equilibria have the same outcome and the same posterior mean E_{β(·|m)}[θ] for (msgLaw σ₁ ⊓ msgLaw σ₂)-almost every message; reason: Definition 2.1 leaves beliefs at off-path messages free, so β* can only be determined on path; at on-path messages the payoff-relevant part of β* is its mean; strategies of two equilibria with the same outcome differ only in how types mix among payoff-maximizing messages, which is what sender optimality already says
--   - reading: burden of proof μ̂ : [0, θ_J] → ℝ^J → μ̂_k(u) ∈ ℝ ∪ {+∞} (`WithTop ℝ`) for every real u, +∞ when no μ ∈ [0,1] has û_k(μ) ≥ u; reason: the printed domain presumes θ_1 ≥ 0 (Appendix A even says û_k has range [0, θ_k]); Appendix A uses μ̂_k(v) = ∞ when θ_k ≤ v; only values at payoffs in [θ_1, θ_J] occur in the statement
--   - encoding: outcome u_σ(t) = payoff of the best feasible message (max) → `outcomeAt`: supremum of E_{β(·|m)}[θ] over feasible m; reason: equal whenever the maximum exists, which sender optimality guarantees for every type
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 3, p. 14 (PDF 15), with footnote 12

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_c5.hex_97.Def_SelDisclosure_IsImitationEq
import Definitions.hex_3c.hex_57.Def_SelDisclosure_burden

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

/-- **Theorem 3** (Existence and uniqueness; Gao, arXiv:2204.07191v3, Theorem 3, p. 14
(PDF 15), with footnote 12). In the main-text model (state-independent data-mass density `g`,
continuous on `[0,1]`, `g(1) = 0`, infinitely left-differentiable) an imitation equilibrium
exists, implemented by the burden of proof `μ̂_k(u) = min{μ : û_k(μ) ≥ u}`, with
1. every `û_j` continuous and weakly increasing on `[0,1]`;
2. every masquerading type `μ f_j` (`θ_j < û_j(μ)`) sending, with probability one, a message
   `μ' f_k` with `μ' = μ̂_k(û_k(μ / r_j(k)))` and `θ_k ∈ A_j(μ)`;
and it is essentially unique: any two imitation equilibria have the same outcome
`û_j(μ)` (`μ ∈ [0,1]`, all `j`) and the same posterior mean at almost every message that is on
path in both.

Formalization note: clause 2 is stated for masquerading types (as printed it would also
constrain truthful types, for which it is false: `A_J(μ) = ∅`); "essentially unique" is read as
uniqueness of the outcome and of on-path posterior means (beliefs at off-path messages are not
pinned down by Definition 2.1, and strategies are only determined up to mixing among
payoff-maximizing messages). -/
theorem theorem_3 {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G) :
    (∃ (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ),
      IsImitationEq G σ β ∧
      (∀ j : Fin J, ContinuousOn (uhat G β j) (Set.Icc 0 1) ∧
        MonotoneOn (uhat G β j) (Set.Icc 0 1)) ∧
      ∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, G.θ j < uhat G β j μ →
        σ (μ, j) {m | ∃ k ∈ targets G β j μ, ∃ μ' : ℝ,
          burden G β k (uhat G β k (imitMass G j k μ)) = (μ' : WithTop ℝ) ∧
          m = dataset G (μ', k)}ᶜ = 0) ∧
    ∀ (σ₁ : Kernel (ℝ × Fin J) (D → ℝ)) (β₁ : (D → ℝ) → Fin J → ℝ)
      (σ₂ : Kernel (ℝ × Fin J) (D → ℝ)) (β₂ : (D → ℝ) → Fin J → ℝ),
      IsImitationEq G σ₁ β₁ → IsImitationEq G σ₂ β₂ →
        (∀ j : Fin J, ∀ μ ∈ Set.Icc (0 : ℝ) 1, uhat G β₁ j μ = uhat G β₂ j μ) ∧
        ∀ᵐ m ∂(msgLaw G σ₁ ⊓ msgLaw G σ₂), postMean G β₁ m = postMean G β₂ m := by sorry

end SelDisclosure
