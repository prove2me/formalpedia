-- Prove2me | Theorems.hex_9c.hex_6b.Thm_SpecBeyondKW_lemma_3_5
-- name    : SpecBeyondKW.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:43.990523+00:00
-- url     : https://prove2.me/theorems/9c6bf8f3-8775-57bb-9056-426a7c5dd53b
-- title:
--   Lemma 3.5 — mixtures of sub-gamma laws with a common mean
-- statement:
--   Suppose $X$ is obtained by first sampling an index $i\in I$ according to a probability measure $\pi$ and then sampling from $X_i$, where each $X_i$ is $(v,c)$-sub-gamma with $\mathbb E[X_i]=\mu$. Then $X$ is $(v,c)$-sub-gamma.
--
--   Differences from the source:
--   - encoding: the family of laws of X_i indexed by i ∈ I → a Markov kernel κ : I → ℝ, and the law of X is π.bind κ; reason: "first sample i, then sample X_i" is the mixture ∫ κ_i dπ(i), which needs measurable dependence on i
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 3.5, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 3.5** (mixtures of sub-gamma random variables), arXiv:2607.27117v1, p. 18. If `X` is obtained by
sampling an index `i ∈ I` from a probability measure `π` and then sampling from `Xᵢ`, where each
`Xᵢ` is `(v, c)`-sub-gamma with `E[Xᵢ] = µ`, then `X` is `(v, c)`-sub-gamma. The law of `Xᵢ` is
`κ i` for a Markov kernel `κ` (measurable dependence on `i`); the law of `X` is the mixture
`π.bind κ = ∫ κ i dπ(i)`. -/
theorem lemma_3_5 {I : Type*} [MeasurableSpace I] (π : Measure I) [IsProbabilityMeasure π]
    (κ : ProbabilityTheory.Kernel I ℝ) [ProbabilityTheory.IsMarkovKernel κ] (v c mu : ℝ)
    (hsub : ∀ i, IsSubGamma (κ i) id v c) (hmean : ∀ i, ∫ x, x ∂(κ i) = mu) :
    IsSubGamma (π.bind κ) id v c := by sorry

end SpecBeyondKW
