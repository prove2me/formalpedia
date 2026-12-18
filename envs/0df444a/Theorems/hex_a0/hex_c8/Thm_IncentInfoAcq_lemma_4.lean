-- Prove2me | Theorems.hex_a0.hex_c8.Thm_IncentInfoAcq_lemma_4
-- name    : IncentInfoAcq.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:51.293487+00:00
-- url     : https://prove2.me/theorems/a0c87e0f-8b04-59f5-a52b-47e1ca8ffe0a
-- title:
--   Lemma 4 — every general transfer has a difference transfer $\tilde t$ with $\lambda(t)=\hat\lambda(\tilde t)$
-- statement:
--   Fix a measurable $A \subseteq \mathbb R$ with $0 < |A| < \infty$ and a lower semicontinuous cost $c$. For a general transfer rule $t(\theta, a)$ whose induced precision $\lambda(t) = \max[\arg\max E(\cdot;t) - c(\cdot)]$ (with the $A$-averaged expected transfer) is well defined, there is an admissible transfer rule $\tilde t(\theta - a)$ depending only on the difference such that the agent, forced to reveal his signal, chooses precision $\lambda(t)$: $\lambda(t) = \hat\lambda(\tilde t)$.
--
--   Differences from the source:
--   - reading: λ(t) = max[argmax E(·; t) − c(·)] used as defined → hypothesis WellPosedFor (EA ϕ A t) c: the argmax has a largest element; reason: the paper's presupposition for λ(t) (footnote 18)
--   - reading: 'a transfer rule t̃(θ − a)' → t̃ admissible (measurable, [0, 1]-valued, vanishing at ±∞); reason: the proof shows t̃ is measurable, [0, 1]-valued and t̃(x) → 0 (p. 39)
--   - encoding: transfer t(θ, a) with a ↦ t(y + a, a) equicontinuous and t(θ, θ + x) → 0 uniformly in θ (Appendix B, p. 36) → IsGeneralTransfer: jointly measurable, [0, 1]-valued, Equicontinuous (fun y a => t (y + a) a), and ∀ ε > 0, ∃ K, ∀ θ x, K < |x| → t θ (θ + x) < ε; reason: measurability makes the integrals meaningful; the rest is the printed assumption
--   - encoding: E(λ; t) = (1/|A|) ∫_{s ∈ A} max_a ∫ t(θ′, a) φ(θ′; s, λ) dθ′ ds for a measurable A, 0 < |A| < ∞ (p. 38) → EA ϕ A t λ with the inner maximum as a supremum (attained by Lemma 3) and EA = 0 at λ = 0; reason: same value; E(0; t) = 0 as in footnote 12, the zero-precision signal being uninformative
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Lemma 4, Appendix B, pp. 38–40

import Mathlib
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer

namespace IncentInfoAcq

/-- **Lemma 4** (arXiv:2410.13978v5, Appendix B, pp. 38–40). Fix a measurable set `A` with
`0 < |A| < ∞`. For a general transfer rule `t(θ, a)` there exists an admissible transfer rule
`t̃(θ − a)` depending only on the difference such that, when forced to reveal his signal, the agent
chooses precision `λ(t)`: `λ(t) = λ̂(t̃)`.

**Formalization Note** `λ(t)` is computed from the `A`-averaged expected transfer `E(·; t)`; the
hypothesis `WellPosedFor (EA ϕ A t) c` is the presupposition that `λ(t) = max[argmax …]` exists. -/
theorem lemma_4 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (c : ℝ → ℝ)
    (hc : LowerSemicontinuousOn c (Set.Ici 0)) (A : Set ℝ) (hA : MeasurableSet A)
    (hA0 : 0 < MeasureTheory.volume A) (hA1 : MeasureTheory.volume A < ⊤) (t : ℝ → ℝ → ℝ)
    (ht : IsGeneralTransfer t) (hwp : WellPosedFor (EA ϕ A t) c) :
    ∃ tt : ℝ → ℝ, IsAdmissible tt ∧ inducedPrecisionGeneral ϕ c A t = inducedPrecisionHat ϕ c tt := by sorry

end IncentInfoAcq
