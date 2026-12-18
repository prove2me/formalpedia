-- Prove2me | Theorems.hex_ce.hex_53.Thm_IncentInfoAcq_lemma_2
-- name    : IncentInfoAcq.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:01.612486+00:00
-- url     : https://prove2.me/theorems/ce537cae-c375-5a71-9cde-f8e146e46cf6
-- title:
--   Lemma 2 — $\partial^2E(\lambda;d)/\partial\lambda\partial d=2\varphi(\lambda d)[1-\eta(\lambda d)]\ge0\iff\eta(\lambda d)\le1$ (corrected: positive support)
-- statement:
--   **Complements or substitutes.** For $\lambda, d > 0$ with $\varphi(\lambda d) > 0$: the cutoff transfer has $E(\lambda;d) = 2\Phi(\lambda d) - 1$, $\partial E(\lambda;d)/\partial\lambda = 2d\varphi(\lambda d)$, the mixed partial is $\partial^2 E(\lambda;d)/\partial\lambda\partial d = 2\varphi(\lambda d)[1 - \eta(\lambda d)]$, and
--   $$\frac{\partial^2 E(\lambda;d)}{\partial\lambda\,\partial d} \ge 0 \iff \eta(\lambda d) \le 1 .$$
--
--   Differences from the source:
--   - correction: ∂²E(λ; d)/∂λ∂d ≥ 0 ⇔ η(λd) ≤ 1 for all λ, d → stated for ϕ(λd) > 0; reason: where ϕ(λd) = 0 the mixed partial 2ϕ(λd)[1 − η(λd)] is 0 ≥ 0 while η(λd) = +∞ (Definition 1), so the equivalence fails (any bounded-support ϕ with λd beyond the support); the proof computes 2ϕ(λd)[1 − η(λd)] (p. 41)
--   - encoding: cutoff d ≥ 0, precision λ → λ > 0 and d > 0; reason: at d = 0 the d-derivative is only one-sided (E(λ; d) = 0 for d < 0); λ = 0 has E ≡ 0
--   - reading: the lemma's E(λ; d) and its partials → also states E(λ; d) = 2Φ(λd) − 1 and ∂E/∂λ = 2dϕ(λd) from the proof; reason: the identities that define the mixed partial (p. 41); they pin the inner derivative
--   - encoding: η(x) = −xϕ′(x)/ϕ(x) for x > 0, η(x) = +∞ where ϕ(x) = 0 (Definition 1) → eta ϕ : ℝ → EReal, ⊤ where ϕ = 0, so η(0) = 0; reason: extended-real values as in Definition 1; η(0) = 0 is Appendix D's convention (p. 58) and the formula's value since ϕ(0) > 0
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 2, p. 18; proof p. 41

import Mathlib
import Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- **Lemma 2** (Complements or Substitutes; arXiv:2410.13978v5, p. 18; proof p. 41; corrected:
positive support). The expected transfer of the cutoff transfer is `E(λ; d) = 2Φ(λd) − 1`, its
`λ`-derivative is `2dϕ(λd)`, the mixed partial `∂²E(λ; d)/∂λ∂d` equals `2ϕ(λd)[1 − η(λd)]`, and
`∂²E(λ; d)/∂λ∂d ≥ 0 ⇔ η(λd) ≤ 1`, for `λ, d > 0` with `ϕ(λd) > 0`.

**Formalization Note** Where `ϕ(λd) = 0` the mixed partial is `0` while `η(λd) = +∞`, so the printed
equivalence fails there; it is stated on the positive support. -/
theorem lemma_2 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (lam d : ℝ) (hlam : 0 < lam) (hd : 0 < d)
    (hpos : 0 < ϕ (lam * d)) :
    E ϕ lam (cutoff d) = 2 * cdf ϕ (lam * d) - 1 ∧
      (∀ d' : ℝ, 0 < d' → HasDerivAt (fun μ => E ϕ μ (cutoff d')) (2 * d' * ϕ (lam * d')) lam) ∧
      HasDerivAt (fun d' => deriv (fun μ => E ϕ μ (cutoff d')) lam)
        (2 * ϕ (lam * d) * (1 - etaReal ϕ (lam * d))) d ∧
      (0 ≤ 2 * ϕ (lam * d) * (1 - etaReal ϕ (lam * d)) ↔ eta ϕ (lam * d) ≤ 1) := by sorry

end IncentInfoAcq
