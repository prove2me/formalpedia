-- Prove2me | Theorems.hex_cb.hex_7c.Thm_PayPersuade_lemma_2
-- name    : PayPersuade.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:54.304513+00:00
-- url     : https://prove2.me/theorems/cb7c2ef8-69b4-5611-97c5-1025eef6f789
-- title:
--   Lemma 2 (Pullback Lemma) — full revelation with the same state–action laws at marginal cost k
-- statement:
--   Fix a contract σ and a period τ, in the §6.1 environment. There is a contract σ* that agrees with σ before period τ. At every on-path period-τ history h_τ, with u = U(h_τ | σ) and μ₀ = μ(h_τ), the continuation of σ* is obedient and has these properties. (1) It reveals the state at almost every on-path h_ς ≿ h_τ, for every ς ≥ τ. (2) Q^{σ*}_ς(· | h_τ) = Q^σ_ς(· | h_τ) for every ς ≥ τ. (3) U(h_τ | σ*) = uRFI(μ₀) and V(h_τ | σ*) = V(h_τ | σ) − k(uRFI(μ₀) − u). (4) The continuations form one jointly Borel contract, and for every Borel set B of period-τ histories there is a contract that plays σ* at the histories succeeding B and σ elsewhere.
--
--   Differences from the source:
--   - encoding: continuation contract σ*_{hτ} → one contract σ* agreeing with σ before τ, whose continuation at every on-path hτ is σ*_{hτ}; reason: a jointly Borel family of continuations is the same thing as one contract on the histories succeeding period τ
--   - encoding: U and uRFI are the unique bounded solutions of their recursions (p. 30) → explicit Neumann series along the no-information belief chain and along M^j μ; reason: the recursions are δ-contractions, so their unique bounded solutions are these series
--   - encoding: "for every history hτ" (Hτ = on-path histories {μς, aς, ŝς}) → every period-τ history at which Receiver has never deviated; reason: the paper's Hτ consists of on-path histories; off-path histories carry the penal code
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 2, pp. 31–32

import Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 2 (Pullback Lemma; arXiv:2503.06007v6, pp. 31–32). Fix a contract `σ` and a period `τ`.
There is a contract `σ*` that agrees with `σ` before `τ` and whose continuation `σ*_{h_τ}` at every
on-path `h_τ` (with `u = U(h_τ | σ)`, `μ₀ = μ(h_τ)`) is obedient and satisfies
(1) the experiment reveals the state at almost every on-path `h_ς ≿ h_τ`;
(2) `Q^{σ*}_ς(· | h_τ) = Q^σ_ς(· | h_τ)` for every `ς ≥ τ`;
(3) `U(σ*_{h_τ}) = uRFI(μ₀)` and `V(σ*_{h_τ}) = V(h_τ | σ) - k (uRFI(μ₀) - u)`;
(4) the continuations form one jointly Borel contract, and replacing `σ(· | h_τ)` by `σ*_{h_τ}` at all
`h_τ` in any Borel `B ⊆ H_τ` yields a contract. -/
theorem lemma_2 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {S : Type*} [MeasurableSpace S] (hS : IsSubsetOfStandardBorel S)
    (E : Env Θ A S) (μ₀ : Belief Θ) (σ : Contract E μ₀) (τ : ℕ) :
    ∃ σstar : Contract E μ₀,
      (∀ n < τ, ∀ h : Hist Θ A S n, SameProfileAt σstar σ h) ∧
      (∀ h : Hist Θ A S τ, ¬ Deviated h →
        ObedientFrom σstar (E.noInfoPenal μ₀) τ h ∧
        (∀ ς, τ ≤ ς → ∀ᵐ x ∂contLaw σstar (E.noInfoPenal μ₀) RStrategy.obey τ h,
          FullyReveals (σstar.experiment ς (x.hist ς))) ∧
        (∀ ς, τ ≤ ς → outcomeLawFrom σstar (E.noInfoPenal μ₀) τ h ς =
          outcomeLawFrom σ (E.noInfoPenal μ₀) τ h ς) ∧
        recValueAt σstar (E.noInfoPenal μ₀) RStrategy.obey τ h = E.uRFI (E.priorAt μ₀ τ h) ∧
        senValueAt σstar (E.noInfoPenal μ₀) τ h = senValueAt σ (E.noInfoPenal μ₀) τ h -
          E.k * (E.uRFI (E.priorAt μ₀ τ h) - recValueAt σ (E.noInfoPenal μ₀) RStrategy.obey τ h)) ∧
      (∀ B : Set (Hist Θ A S τ), MeasurableSet B → ∃ σB : Contract E μ₀,
        ∀ φ (h : Hist Θ A S φ), (SucceedsSome B h → SameProfileAt σB σstar h) ∧
          (¬ SucceedsSome B h → SameProfileAt σB σ h)) := by sorry

end PayPersuade
