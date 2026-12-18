-- Prove2me | Theorems.hex_83.hex_f6.Thm_PayPersuade_lemma_1
-- name    : PayPersuade.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:06.927306+00:00
-- url     : https://prove2.me/theorems/83f6d715-a9f2-5547-be0b-6935176c30ab
-- title:
--   Lemma 1 — FE–SP equivalence, existence and uniqueness of the FE solution, concavity and the slope bound
-- statement:
--   Suppose M and Ψ are weak-* continuous (Ŝ a subset of a standard Borel space). Then there is V on X with the following properties. (1) For every (ū, μ₀) ∈ X, V(ū, μ₀) is the maximum (attained) of Sender's payoff over obedient contracts at prior μ₀ with U(σ) ≥ ū, and V(U(μ₀), μ₀) = V*(μ₀, δ) for every μ₀. (2) V is Borel and bounded on X and solves (FE) on X. Every bounded Borel solution of (FE) agrees with V on X. V is upper semicontinuous on X, and the maximum in (FE) is attained at every point of X. (3) For every μ, V(·, μ) is concave and nonincreasing on {ū : (ū, μ) ∈ X}, and at every such ū < (1−δ)C − ‖u‖ its right derivative exists and is at least −k.
--
--   Differences from the source:
--   - encoding: U and uRFI are the unique bounded solutions of their recursions (p. 30) → explicit Neumann series along the no-information belief chain and along M^j μ; reason: the recursions are δ-contractions, so their unique bounded solutions are these series
--   - encoding: Ψ : Δ(Θ) → Δ(Δ(Θ)) weak-* continuous → for every bounded continuous f on Δ(Θ), μ ↦ ∫ f dΨ(μ) is continuous; reason: this is the definition of weak-* continuity into Δ(Δ(Θ))
--   - encoding: V′₊(ū, μ) ≥ −k → the right derivative exists (HasDerivWithinAt on [ū, ∞)) and is ≥ −k; reason: for a concave nonincreasing function the right derivative exists and is finite at every point of the domain other than its right end
--   - encoding: "(FE) has a unique bounded Borel solution V on X" → V is Borel on ℝ × Δ(Θ) and bounded on X, and any Borel W bounded on X that solves (FE) agrees with V on X; reason: a Borel function on the Borel set X extends to a Borel function on ℝ × Δ(Θ)
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 1, p. 31

import Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 1 (arXiv:2503.06007v6, p. 31). Suppose `M` and `Ψ` are weak-* continuous. Then there is
`V` on `X` such that
(1) for every `(ū, μ₀) ∈ X`, `V(ū, μ₀)` is the maximum of Sender's payoff over obedient contracts at
prior `μ₀` with `U(σ) ≥ ū`, and `V(U(μ₀), μ₀) = V*(μ₀, δ)`;
(2) `V` is a bounded Borel solution of (FE) on `X`, the unique one, upper semicontinuous on `X`, and
the maximum in (FE) is attained;
(3) `V(·, μ)` is concave and nonincreasing, with right derivative `V'₊(ū, μ) ≥ -k` for every
`ū < (1 - δ)C - ‖u‖`. -/
theorem lemma_1 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {S : Type*} [MeasurableSpace S] (hS : IsSubsetOfStandardBorel S)
    (E : Env Θ A S) (hM : E.NextPriorContinuous) (hΨ : E.PublicPosteriorContinuous) :
    ∃ V : ℝ × Belief Θ → ℝ,
      (∀ x ∈ E.promiseSet, IsGreatest (seqValues E x.1 x.2) (V x)) ∧
      (∀ μ₀ : Belief Θ, V (E.noInfoValue μ₀, μ₀) = Vstar E μ₀) ∧
      Measurable V ∧ (∃ B : ℝ, ∀ x ∈ E.promiseSet, |V x| ≤ B) ∧ E.SolvesFE V ∧
      (∀ W : ℝ × Belief Θ → ℝ, Measurable W → (∃ B : ℝ, ∀ x ∈ E.promiseSet, |W x| ≤ B) →
        E.SolvesFE W → ∀ x ∈ E.promiseSet, W x = V x) ∧
      UpperSemicontinuousOn V E.promiseSet ∧
      (∀ x ∈ E.promiseSet, V x ∈ E.feValues V x) ∧
      ∀ μ : Belief Θ,
        ConcaveOn ℝ {ū | (ū, μ) ∈ E.promiseSet} (fun ū => V (ū, μ)) ∧
        AntitoneOn (fun ū => V (ū, μ)) {ū | (ū, μ) ∈ E.promiseSet} ∧
        ∀ ū, (ū, μ) ∈ E.promiseSet → ū < (1 - E.δ) * E.C - supNorm E.u →
          ∃ d : ℝ, HasDerivWithinAt (fun ū' => V (ū', μ)) d (Set.Ici ū) ū ∧ -E.k ≤ d := by sorry

end PayPersuade
