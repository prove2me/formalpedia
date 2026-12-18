-- Prove2me | Theorems.hex_98.hex_3e.Thm_IncentInfoAcq_lemma_3
-- name    : IncentInfoAcq.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:41.31852+00:00
-- url     : https://prove2.me/theorems/983e4c4d-1b9b-58e3-913a-774556f7d3ce
-- title:
--   Lemma 3 — for general transfers $t(\theta,a)$ the maximum over reports is attained
-- statement:
--   Let $t(\theta, a)$ be a general transfer rule (measurable, $[0,1]$-valued, $a \mapsto t(y + a, a)$ equicontinuous in $y$, $t(\theta,\theta + x) \to 0$ uniformly in $\theta$ as $|x|\to\infty$). For every signal $s$ and precision $\lambda > 0$, the maximum $\max_{a\in\mathbb R}\int t(\theta', a)\,\phi(\theta'; s,\lambda)\,d\theta'$ is attained.
--
--   Differences from the source:
--   - reading: the maximum … is well-defined → some a attains the supremum over reports; reason: the proof shows exactly attainment (pp. 37–38)
--   - encoding: precision λ → λ > 0; reason: φ(·; s, 0) is not a density
--   - encoding: transfer t(θ, a) with a ↦ t(y + a, a) equicontinuous and t(θ, θ + x) → 0 uniformly in θ (Appendix B, p. 36) → IsGeneralTransfer: jointly measurable, [0, 1]-valued, Equicontinuous (fun y a => t (y + a) a), and ∀ ε > 0, ∃ K, ∀ θ x, K < |x| → t θ (θ + x) < ε; reason: measurability makes the integrals meaningful; the rest is the printed assumption
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 3, Appendix B, pp. 36–37

import Mathlib
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer

namespace IncentInfoAcq

/-- **Lemma 3** (arXiv:2410.13978v5, Appendix B, pp. 36–37). For a general transfer rule `t(θ, a)`
(measurable, `[0, 1]`-valued, `a ↦ t(y + a, a)` equicontinuous in `y`, `t(θ, θ + x) → 0` uniformly in
`θ`), every signal `s` and precision `λ > 0`, the maximum
`max_{a ∈ ℝ} ∫ t(θ′, a) φ(θ′; s, λ) dθ′` is attained. -/
theorem lemma_3 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ → ℝ) (ht : IsGeneralTransfer t)
    (s lam : ℝ) (hlam : 0 < lam) :
    ∃ a : ℝ, ∀ a' : ℝ, generalPayoff ϕ t lam s a' ≤ generalPayoff ϕ t lam s a := by sorry

end IncentInfoAcq
