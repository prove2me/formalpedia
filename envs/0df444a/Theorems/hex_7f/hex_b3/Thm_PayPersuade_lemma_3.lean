-- Prove2me | Theorems.hex_7f.hex_b3.Thm_PayPersuade_lemma_3
-- name    : PayPersuade.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:50.314614+00:00
-- url     : https://prove2.me/theorems/7fb3e697-9f7f-5a7c-aeaa-758b8007f585
-- title:
--   Lemma 3 (Squeezing Lemma) — removing the exceptional histories of one period without changing optimality or earlier payoffs
-- statement:
--   Fix an optimal contract σ* and a period ς, in the §6.1 environment. There is an optimal contract σ̄ with three properties. (1) The exceptional set H_ς(σ̄) is empty. (2) σ̄ prescribes the same experiment–recommendation law and transfer rule as σ* at every history that does not succeed some h_ς ∈ H_ς(σ*). (3) At every history h_φ with φ ≤ ς, both players' continuation payoffs are the same under σ̄ and σ*.
--
--   Differences from the source:
--   - encoding: Sender commits to a signal structure S : Θ → Δ(S) and Receiver best-responds; histories record signals and actions (pp. 7–9) → a contract is a Borel kernel giving, at every history, a joint law of (posterior, recommended action) whose posterior marginal is Bayes-plausible at the current prior, plus a Borel transfer rule into [0, C]; histories record posterior, recommendation, action, public signal and the public draw; reason: the paper itself adopts this belief-plus-recommendation representation (p. 7 and footnote 17); public draws are part of histories (footnote 9)
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 3, p. 33

import Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 3 (Squeezing Lemma; arXiv:2503.06007v6, p. 33). Fix an optimal `σ*` and `ς ∈ ℕ`. There is
an optimal `σ̄` with (1) `H_ς(σ̄) = ∅`; (2) `σ̄(h_φ) = σ*(h_φ)` unless `h_φ ≿ h_ς` for some
`h_ς ∈ H_ς(σ*)`; (3) both players' continuation payoffs at every history `h_φ`, `φ ≤ ς`, are the
same under `σ̄` and `σ*`. -/
theorem lemma_3 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {S : Type*} [MeasurableSpace S] (hS : IsSubsetOfStandardBorel S)
    (E : Env Θ A S) (μ₀ : Belief Θ) (σstar : Contract E μ₀) (hopt : Optimal σstar) (ς : ℕ) :
    ∃ σbar : Contract E μ₀, Optimal σbar ∧
      exceptionalSet σbar (E.noInfoPenal μ₀) ς = ∅ ∧
      (∀ φ (h : Hist Θ A S φ), ¬ SucceedsSome (exceptionalSet σstar (E.noInfoPenal μ₀) ς) h →
        SameProfileAt σbar σstar h) ∧
      ∀ φ, φ ≤ ς → ∀ h : Hist Θ A S φ,
        recValueAt σbar (E.noInfoPenal μ₀) RStrategy.obey φ h =
          recValueAt σstar (E.noInfoPenal μ₀) RStrategy.obey φ h ∧
        senValueAt σbar (E.noInfoPenal μ₀) φ h = senValueAt σstar (E.noInfoPenal μ₀) φ h := by sorry

end PayPersuade
