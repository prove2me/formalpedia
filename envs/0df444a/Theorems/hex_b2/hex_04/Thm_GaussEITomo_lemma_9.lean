-- Prove2me | Theorems.hex_b2.hex_04.Thm_GaussEITomo_lemma_9
-- name    : GaussEITomo.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:01.81527+00:00
-- url     : https://prove2.me/theorems/b204157a-62f7-5f8f-8805-b22cc944698f
-- title:
--   Lemma 9 — Gaussian mean and relative covariance concentration (S83)-(S86) with $\chi=\sqrt n+\sqrt{2\log(2/\delta)}$
-- statement:
--   Let $\hat x_1,\dots,\hat x_N$ ($N\ge1$) be i.i.d. samples of the $n$-dimensional Gaussian $N(\mu,\Sigma)$, $\Sigma$ positive definite, with $\hat\mu=\frac1N\sum_i\hat x_i$ and $\hat\Sigma=\frac1N\sum_i(\hat x_i-\hat\mu)(\hat x_i-\hat\mu)^{\mathsf T}$, and let $\delta\in(0,1)$, $\chi=\sqrt n+\sqrt{2\log(2/\delta)}$, $\zeta=2\chi/\sqrt N+2\chi^2/N$. Then
--
--   1. with probability at least $1-\delta$: $\|\mu-\hat\mu\|_2\le\frac{\chi}{\sqrt N}\sqrt{\|\Sigma\|_\infty}$ (S83) and $\|\hat\Sigma-\Sigma\|_\infty\le\zeta\|\Sigma\|_\infty$ (S84);
--   2. with probability at least $1-\delta$: $\|\Sigma^{-1/2}(\hat\mu-\mu)\|_2\le\chi/\sqrt N$ (S85) and $(1-\zeta)\Sigma\le\hat\Sigma\le(1+\zeta)\Sigma$ (S86).
--
--   Differences from the source:
--   - reading: "Eq. (S83) and Eq. (S84) also imply (S85), (S86)" → two events, each of probability at least $1-\delta$: (S83)∧(S84) and (S85)∧(S86); reason: the proof obtains (S85)-(S86) by applying (S83)-(S84) to the whitened samples $\Sigma^{-1/2}(\hat x_i-\mu)\sim N(0,\mathbb 1)$
--   - encoding: "with probability at least $1-\delta$, P holds" → a measurable event of probability at least $1-\delta$ on which P holds (`WithProbAtLeast`); reason: the inner-measure form; it never uses the outer measure of a non-measurable set
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 9, p. 22, Eqs. (S82)-(S86)

import Mathlib
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory

namespace GaussEITomo

/-- **Lemma 9 (relative error estimation of the covariance matrix).** arXiv:2508.14979v2,
Lemma 9, p. 22, Eqs. (S82)-(S86).

Let `x̂₁, …, x̂_N` (`N ≥ 1`) be i.i.d. samples of the `n`-dimensional Gaussian `N(µ, Σ)`
(`Σ` positive definite), `µ̂ = (1/N)∑ x̂_i`, `Σ̂ = (1/N)∑ (x̂_i − µ̂)(x̂_i − µ̂)ᵀ`,
`χ = √n + √(2 log(2/δ))`, `ζ = 2χ/√N + 2χ²/N`, `δ ∈ (0, 1)`. Then
1. with probability at least `1 − δ`, `‖µ − µ̂‖₂ ≤ (χ/√N)√‖Σ‖∞` (S83) and `‖Σ̂ − Σ‖∞ ≤ ζ‖Σ‖∞` (S84);
2. with probability at least `1 − δ`, `‖Σ^{−1/2}(µ̂ − µ)‖₂ ≤ χ/√N` (S85) and
   `(1 − ζ)Σ ≤ Σ̂ ≤ (1 + ζ)Σ` (S86).

**Formalization Note.** "Eq. (S83) and Eq. (S84) also imply (S85), (S86)" is read as in the proof:
(S85)-(S86) are (S83)-(S84) for the whitened samples `Σ^{−1/2}(x̂_i − µ) ∼ N(0, 𝟙)`, so each pair
holds jointly with probability at least `1 − δ`. Logarithms are natural; `‖·‖∞` is the operator
norm; `≤` between matrices is the Loewner order. -/
theorem lemma_9 (n N : ℕ) (hN : 1 ≤ N) (μ : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosDef) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    WithProbAtLeast (Measure.pi fun _ : Fin N => gaussLaw μ C) (1 - δ) (fun x =>
        vnorm2 (μ - sampleMean x) ≤
            chi n δ / Real.sqrt N * Real.sqrt (AgnGaussTomo.opNorm C) ∧
          AgnGaussTomo.opNorm (empCov x - C) ≤ zeta (chi n δ) N * AgnGaussTomo.opNorm C) ∧
      WithProbAtLeast (Measure.pi fun _ : Fin N => gaussLaw μ C) (1 - δ) (fun x =>
        vnorm2 ((invSqrt C).mulVec (sampleMean x - μ)) ≤ chi n δ / Real.sqrt N ∧
          (empCov x - (1 - zeta (chi n δ) N) • C).PosSemidef ∧
          ((1 + zeta (chi n δ) N) • C - empCov x).PosSemidef) := by sorry

end GaussEITomo
