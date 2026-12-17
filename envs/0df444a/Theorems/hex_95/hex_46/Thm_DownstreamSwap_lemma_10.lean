-- Prove2me | Theorems.hex_95.hex_46.Thm_DownstreamSwap_lemma_10
-- name    : DownstreamSwap.lemma_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:12.135645+00:00
-- url     : https://prove2.me/theorems/95463de3-fbaa-5511-bac5-f24f88456210
-- title:
--   Lemma 10 — two-sided Freedman bound: $\Pr(|\sum_tX_t|>2\sqrt{V\ln(1/\delta)}+3b\ln(1/\delta))\le8\ln(T)\,\delta$
-- statement:
--   Let $(\Omega,\mu)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$, $T\ge3$, $b\in\mathbb R$, and $X_1,\dots,X_T$ a martingale difference sequence: $X_t$ is $\mathcal F_t$-measurable, $|X_t|\le b$, and $\mathbb E[X_t\mid\mathcal F_{t-1}]=0$. Let $V=\sum_{t=1}^T\mathbb E[X_t^2\mid\mathcal F_{t-1}]$. Then for every $0<\delta<1/e$,
--   $$\Pr\Big(\Big|\sum_{t=1}^TX_t\Big|>2\sqrt{V\ln(1/\delta)}+3b\ln(1/\delta)\Big)\le8\ln(T)\,\delta.$$
--
--   Differences from the source:
--   - encoding: X_1, …, X_T a martingale difference sequence with filtration {F_t}_{t=0}^T and |X_t| ≤ b → a probability measure μ on Ω, a filtration ℱ indexed by ℕ, and for 1 ≤ t ≤ T: X_t is ℱ t-strongly measurable, condExp (ℱ (t − 1)) μ X_t = 0 a.e., and |X_t ω| ≤ b for every ω; reason: the standard meaning of a bounded martingale difference sequence; integrability follows from measurability and the bound
--   - encoding: V = Σ_t E[X_t² | F_{t−1}]; Pr(|Σ_t X_t| > 2√(V ln(1/δ)) + 3b ln(1/δ)) → V built from Mathlib's condExp (ℱ (t − 1)) μ (X_t²); the (outer) measure of the event is at most ofReal(8 ln T · δ); reason: another version of the conditional expectation changes the event only on a null set; the outer measure equals the probability for a measurable event and is never smaller
--   - encoding: for any δ < 1/e and T ≥ 3 → 0 < δ < 1/e and T ≥ 3; reason: δ is a probability level (the proof of Lemma 4 sets δ′ = δ/(16d|E| ln T)); ln(1/δ) is undefined for δ ≤ 0
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 10, p. 21

import Mathlib

namespace DownstreamSwap

open MeasureTheory

/-- **Lemma 10** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 10, p. 21). Suppose `X_1, …, X_T` is a martingale difference sequence
with filtration `{F_t}_{t=0}^T` and `|X_t| ≤ b`. Let `V = ∑_{t=1}^T E[X_t² | F_{t−1}]` be the sum
of conditional variances of the `X_t`'s. Then for any `δ < 1/e` and `T ≥ 3`,
`Pr(|∑_{t=1}^T X_t| > 2√(V ln(1/δ)) + 3b ln(1/δ)) ≤ 8 ln(T) δ`.

**Formalization Note.**
* The probability space is `(Ω, μ)` with `μ` a probability measure and `ℱ` a filtration indexed
  by `ℕ` (only `ℱ 0, …, ℱ T` matter). "Martingale difference sequence" is: for `1 ≤ t ≤ T`,
  `X_t` is `ℱ t`-measurable and `E[X_t | ℱ (t − 1)] = 0` almost surely. Integrability follows
  from measurability and the bound `|X_t| ≤ b` (stated for every outcome, as printed).
* Conditional expectations are Mathlib's `condExp`; `V` uses its version of `E[X_t² | ℱ (t−1)]`,
  which changes the event only on a null set.
* `0 < δ` makes `ln(1/δ)` meaningful (the paper's `δ` is a probability level); `δ < 1/e` and
  `T ≥ 3` are as printed. The probability of the (possibly non-measurable) event is its outer
  measure, which equals the probability for a measurable event.
* The paper derives this two-sided form from Lemma 9 (Kakade and Tewari 2008, Lemma 3) by
  applying it to `X` and to `−X`; Lemma 9 itself is a quoted result and is not a separate item.
-/
theorem lemma_10 {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (T : ℕ) (X : ℕ → Ω → ℝ) (b : ℝ)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (X t))
    (hbound : ∀ t ∈ Finset.Icc 1 T, ∀ ω, |X t ω| ≤ b)
    (hmds : ∀ t ∈ Finset.Icc 1 T, condExp (ℱ (t - 1)) μ (X t) =ᵐ[μ] 0)
    (δ : ℝ) (hδ : 0 < δ) (hδe : δ < 1 / Real.exp 1) (hT : 3 ≤ T) :
    μ {ω | 2 * Real.sqrt ((∑ t ∈ Finset.Icc 1 T,
              condExp (ℱ (t - 1)) μ (fun ω' => X t ω' ^ 2) ω) * Real.log (1 / δ)) +
            3 * b * Real.log (1 / δ) < |∑ t ∈ Finset.Icc 1 T, X t ω|} ≤
      ENNReal.ofReal (8 * Real.log T * δ) := by sorry

end DownstreamSwap
