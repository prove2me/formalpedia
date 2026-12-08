-- Prove2me | Theorems.hex_99.hex_21.Thm_ShirokovInputDim_lemma_1
-- name    : ShirokovInputDim.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:13.588102+00:00
-- url     : https://prove2.me/theorems/9921d276-f991-5ab6-ae7c-ef25fa56ce87
-- title:
--   Lemma 1 — $\|U\rho U^*-V\rho V^*\|_1\le2\|U-V\|$ for isometries $U,V$
-- statement:
--   Let $U$ and $V$ be isometries from a separable Hilbert space $H$ into a separable Hilbert space $H'$ (finite- or infinite-dimensional). Then for every state $\rho\in\mathfrak S(H)$
--   $$\|U\rho U^*-V\rho V^*\|_1\le2\|U-V\|,$$
--   where $\|\cdot\|_1$ is the trace norm and $\|U-V\|$ the operator norm.
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Lemma 1, p. 6

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01

open scoped ENNReal NNReal

namespace ShirokovInputDim

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize)
open QAlgorithms.Papers.Independent.Frontier18.P01 (boundedConjugation)

/-- Lemma 1 (arXiv:1604.00568v1, p. 6). If `U` and `V` are isometries from `H = ℓ²(H₁)` into
`H′ = ℓ²(H₂)` (separable, finite- or infinite-dimensional), then
`‖UρU* − VρV*‖₁ ≤ 2‖U − V‖` for every state `ρ` in `S(H)`; `‖·‖₁` is the trace norm and
`‖U − V‖` the operator norm. -/
theorem lemma_1 {H₁ H₂ : Type} [Countable H₁] [Countable H₂]
    (U V : Hilbert H₁ →ₗᵢ[ℂ] Hilbert H₂) (ρ : State H₁) :
    traceSize (boundedConjugation U.toContinuousLinearMap ρ.coefficients -
        boundedConjugation V.toContinuousLinearMap ρ.coefficients) ≤
      2 * ((‖U.toContinuousLinearMap - V.toContinuousLinearMap‖₊ : ℝ≥0) : ℝ≥0∞) := by sorry

end ShirokovInputDim
