-- Prove2me | Theorems.hex_b4.hex_0d.Thm_UniformKIV_coupling_quantile_comparisons
-- name    : UniformKIV.coupling_quantile_comparisons
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:56.750115+00:00
-- url     : https://prove2.me/theorems/b40d9b24-6d9d-544a-8565-97d8c7b52462
-- title:
--   From Gaussian and bootstrap couplings to quantile comparisons
-- statement:
--   Let $D$ be a random element with law $P$ and $\nu$ a probability law on a normed space $H$. Let $G(D)\in H$ be a measurable statistic and $b\in H$ a bias with $\|b\|\le B$. Suppose that:
--
--   1. **Gaussian coupling.** Some coupling of $D$ and $Z\sim\nu$ has $P(\|G(D)-Z\|>Q)\le\eta$.
--   2. **Bootstrap coupling.** For every $D$ there is a joint law of multipliers $\xi\sim\rho$ and $Z'\sim\nu$ with $P_D[P(\|Z'-B_D(\xi)\|>R\mid D)>\eta]\le\eta$, where $\xi\mapsto B_D(\xi)$ is measurable.
--   3. **Variance lower bound.** $\nu(\|Z\|<L)<1-\chi-\eta$ with $L>0$.
--
--   Assume moreover $0<\eta<\chi<1$, $Q,R\ge0$ and $\delta_0>0$, and put $d=Q+R+B+\delta_0$. Let $\hat t(D)$ be the upper $\chi$-quantile $\inf\{t\ge0:P(\|B_D(\xi)\|>t\mid D)\le\chi\}$. Then there are $q_-\ge L$ and $q_+$ such that
--
--   1. outside an event of probability at most $\eta$, $q_--d\le\hat t(D)\le q_++d$;
--   2. the error $e=\|G(D)+b\|$ satisfies
--   $$P(e\le q_-+d)\ge1-\chi-2\eta,\qquad P(e\le q_+-d)\le1-\chi+2\eta .$$
--
--   Here $q_\mp$ are (near-)quantiles of $\|Z\|$ at levels $1-\chi\mp\eta$. These are steps 1-2 of the incremental-factor argument of Singh and Vijaykumar, Proposition 1(a), as used for Theorem 1.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578, https://arxiv.org/abs/2302.06578, proof of Proposition 1(a), pp. 64-66; Lob, Singh and Vijaykumar, arXiv:2511.21603v3, Appendix I.3, pp. 103-104.

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open MeasureTheory UniformKIV

theorem UniformKIV.coupling_quantile_comparisons {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (ν : Measure H) [IsProbabilityMeasure ν]
    (G : Ω → H) (hG : Measurable G) (b : H)
    (Bt : Ω → Ξ → H) (hBt : ∀ ω, Measurable (Bt ω))
    (π : Measure (Ω × H)) (hπ1 : π.map Prod.fst = P) (hπ2 : π.map Prod.snd = ν)
    (κ : Ω → Measure (Ξ × H)) (hκ : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ1 : ∀ ω, (κ ω).map Prod.fst = ρ) (hκ2 : ∀ ω, (κ ω).map Prod.snd = ν)
    (χ η Q R Bb L δ0 : ℝ) (hχ1 : χ < 1) (hη : 0 < η) (hηχ : η < χ)
    (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hδ0 : 0 < δ0) (hL : 0 < L)
    (hGC : (π {p | Q < ‖G p.1 - p.2‖}).toReal ≤ η)
    (hBC : (P {ω | η < (κ ω {p | R < ‖p.2 - Bt ω p.1‖}).toReal}).toReal ≤ η)
    (hb : ‖b‖ ≤ Bb) (hVL : (ν {z | ‖z‖ < L}).toReal < 1 - χ - η) :
    ∃ qlo qhi : ℝ, L ≤ qlo ∧
      (∃ E : Set Ω, (P Eᶜ).toReal ≤ η ∧ ∀ ω ∈ E,
        qlo - (Q + R + Bb + δ0) ≤ upperQuantile (ρ.map fun ξ => ‖Bt ω ξ‖) χ ∧
        upperQuantile (ρ.map fun ξ => ‖Bt ω ξ‖) χ ≤ qhi + (Q + R + Bb + δ0)) ∧
      1 - χ - 2 * η ≤ (P {ω | ‖G ω + b‖ ≤ qlo + (Q + R + Bb + δ0)}).toReal ∧
      (P {ω | ‖G ω + b‖ ≤ qhi - (Q + R + Bb + δ0)}).toReal ≤ 1 - χ + 2 * η := by sorry
