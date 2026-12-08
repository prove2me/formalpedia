-- Prove2me | Theorems.hex_a7.hex_eb.Thm_QDriftConc_lemma_3_4
-- name    : QDriftConc.lemma_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:58.58619+00:00
-- url     : https://prove2.me/theorems/a7ebdd33-ad92-519c-932c-72dda0bdde4a
-- title:
--   Lemma 3.4 — unitary channels: pure-state, diamond and averaged (factor 2) bounds
-- statement:
--   Let $U,V$ be unitaries on $\mathbb C^d$, $\mathcal U(\rho)=U\rho U^\dagger$, $\mathcal V(\rho)=V\rho V^\dagger$.
--   1. For every unit vector $\psi$: $\tfrac12\|\mathcal U(|\psi\rangle\langle\psi|)-\mathcal V(|\psi\rangle\langle\psi|)\|_1\le\|(U-V)\psi\|_{\ell_2}$.
--   2. $\tfrac12\|\mathcal U-\mathcal V\|_\diamond\le\|U-V\|$.
--   3. For a random unitary $V$ (any law on a probability space), with $(\mathbb E\mathcal V)(X)=\mathbb E[VXV^\dagger]$: $\tfrac12\|\mathcal U-\mathbb E\mathcal V\|_\diamond\le2\|U-\mathbb EV\|$.
--
--   $\|\cdot\|_1$ is the trace norm, $\|\cdot\|$ the operator norm and $\|\cdot\|_\diamond$ the unnormalized diamond norm of Eq. (18). Clause 3 is the paper's corrected (v4) form with the factor 2.
--
--   Differences from the source:
--   - encoding: ‖Φ‖⋄ = max over pure |Ψ⟩ on ℂ^d ⊗ ℂ^d of ‖(Φ ⊗ I)(|Ψ⟩⟨Ψ|)‖₁ (Eq. (18), unnormalized) → published QDriftCompiler.diamondNorm: sup over all X on ℂ^d ⊗ ℂ^d with ‖X‖₁ = 1 of ‖(Φ ⊗ id)(X)‖₁, in ℝ≥0∞; ½‖·‖⋄ is diamondNorm/2; reason: for Hermiticity-preserving maps (every difference of channels used here) the supremum over trace-norm-one inputs is attained at a pure state, so the two agree
--   - encoding: random unitary V with average channel E𝒱(X) = E[VXV†] and mean EV → a measurable V : Ω → ℂ^{d×d}, unitary at every ω, on a probability space; EV entrywise integral; E𝒱 = avgChannel (defined on matrix units); reason: a random variable with any law; avgChannel equals E[VXV†] for bounded (unitary) V
--   - encoding: 𝒰(|ψ⟩⟨ψ|) = U|ψ⟩⟨ψ|U† for a pure state |ψ⟩ → pureState (U ψ) = (Uψ)(Uψ)† for a unit vector ψ; reason: the same operator
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Lemma 3.4 (p. 16)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Lemma 3.4** (p. 16). For unitaries `U, V` on `ℂ^d` with channels `𝒰(ρ) = UρU†`,
`𝒱(ρ) = VρV†`:
(a) `½‖𝒰(|ψ⟩⟨ψ|) − 𝒱(|ψ⟩⟨ψ|)‖₁ ≤ ‖(U − V)|ψ⟩‖_{ℓ2}` for every unit vector `ψ`;
(b) `½‖𝒰 − 𝒱‖⋄ ≤ ‖U − V‖`;
(c) for a random unitary `V` (any law on a probability space),
`½‖𝒰 − E[𝒱]‖⋄ ≤ 2‖U − E[V]‖`.
`‖·‖⋄` is the unnormalized diamond norm (Eq. (18)), `‖·‖₁` the trace norm. -/
theorem lemma_3_4 {d : ℕ} :
    (∀ U V : Op d, IsUnitary U → IsUnitary V → ∀ ψ : Fin d → ℂ, IsUnitVec ψ →
      QAlgorithms.traceNorm (pureState (U *ᵥ ψ) - pureState (V *ᵥ ψ)) / 2 ≤
        vnorm ((U - V) *ᵥ ψ)) ∧
    (∀ U V : Op d, IsUnitary U → IsUnitary V →
      diamondNorm (unitaryChannel U - unitaryChannel V) / 2 ≤
        ENNReal.ofReal (opNorm (U - V))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (U : Op d) (V : Ω → Op d), IsUnitary U → Measurable V → (∀ ω, IsUnitary (V ω)) →
      diamondNorm (unitaryChannel U - avgChannel μ V) / 2 ≤
        ENNReal.ofReal (2 * opNorm (U - expectMat μ V))) := by sorry

end QDriftConc
