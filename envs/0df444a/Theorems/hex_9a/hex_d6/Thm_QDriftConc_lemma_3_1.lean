-- Prove2me | Theorems.hex_9a.hex_d6.Thm_QDriftConc_lemma_3_1
-- name    : QDriftConc.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:56.368921+00:00
-- url     : https://prove2.me/theorems/9ad64064-9164-5cc2-88d8-f657a424bbc5
-- title:
--   Lemma 3.1 (mixing lemma) — $\|\mathcal U-\mathbb E\mathcal V\|_\diamond\le4\|U-\mathbb EV\|$
-- statement:
--   Let $U$ be a fixed unitary on $\mathbb C^d$ and $V$ a random unitary (any law on a probability space). With $\mathcal U(X)=UXU^\dagger$ and $(\mathbb E\mathcal V)(X)=\mathbb E[VXV^\dagger]$,
--   $$\|\mathcal U-\mathbb E\mathcal V\|_\diamond\le4\,\|U-\mathbb EV\|,$$
--   with the unnormalized diamond norm (Eq. (18)) and the operator norm.
--
--   Differences from the source:
--   - encoding: ‖Φ‖⋄ = max over pure |Ψ⟩ on ℂ^d ⊗ ℂ^d of ‖(Φ ⊗ I)(|Ψ⟩⟨Ψ|)‖₁ (Eq. (18), unnormalized) → published QDriftCompiler.diamondNorm: sup over all X on ℂ^d ⊗ ℂ^d with ‖X‖₁ = 1 of ‖(Φ ⊗ id)(X)‖₁, in ℝ≥0∞; ½‖·‖⋄ is diamondNorm/2; reason: for Hermiticity-preserving maps (every difference of channels used here) the supremum over trace-norm-one inputs is attained at a pure state, so the two agree
--   - encoding: random unitary V with average channel E𝒱(X) = E[VXV†] and mean EV → a measurable V : Ω → ℂ^{d×d}, unitary at every ω, on a probability space; EV entrywise integral; E𝒱 = avgChannel (defined on matrix units); reason: a random variable with any law; avgChannel equals E[VXV†] for bounded (unitary) V
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.1 (p. 7)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.1** (Mixing lemma, p. 7). For a fixed unitary `U` and a random unitary `V`
(any law on a probability space), `‖𝒰 − E𝒱‖⋄ ≤ 4‖U − EV‖`, where `𝒰(X) = UXU†`,
`(E𝒱)(X) = E[VXV†]`, `‖·‖⋄` the unnormalized diamond norm and `‖·‖` the operator norm. -/
theorem lemma_3_1 {d : ℕ} (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Op d) (V : Ω → Op d) (hU : IsUnitary U)
    (hVm : Measurable V) (hV : ∀ ω, IsUnitary (V ω)) :
    diamondNorm (unitaryChannel U - avgChannel μ V) ≤
      ENNReal.ofReal (4 * opNorm (U - expectMat μ V)) := by sorry

end QDriftConc
