-- Prove2me | Theorems.hex_b0.hex_c9.Thm_FoundationsRL_LSVI_supermart_tail
-- name    : FoundationsRL.LSVI.supermart_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:26.15705+00:00
-- url     : https://prove2.me/theorems/b0c90ecd-b119-57c7-9a4c-beb745a95b09
-- title:
--   Exponential supermartingale tail for bounded martingale differences with predictable weights
-- statement:
--   Exponential supermartingale tail bound for predictable-weighted bounded martingale differences (the conditional Hoeffding / Freedman-type step used for Lemma 27 and for the Azuma step of Proposition 46).
--
--   Let $(\Omega,\mathcal F,\mu)$ be a probability space with an increasing family of sub-$\sigma$-algebras $(\mathcal G_n)_{n\ge0}$. For $n<N$ let $b_n,m_n$ be bounded $\mathcal G_n$-measurable, and let $\eta_n$ be $\mathcal G_{n+1}$-measurable with $m_n\le\eta_n\le m_n+2$ almost surely and $\mathbb E[Y\eta_n]=0$ for every bounded $\mathcal G_n$-measurable $Y$. Then for every $\lambda>0$ and $\ell\in\mathbb R$,
--   $$\mu\Big(\sum_{n<N}b_n\eta_n>\frac\lambda2\sum_{n<N}b_n^2+\frac\ell\lambda\Big)\le e^{-\ell}.$$
--
--   The bound follows the method of exponential supermartingales; it is the self-contained concentration tool for adaptively collected regression data.
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem supermart_tail {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ n, G n ≤ mΩ)
    (hmono : Monotone G) (N : ℕ) (η b m : ℕ → Ω → ℝ) (Bd : ℝ)
    (hb : ∀ n < N, Measurable[G n] (b n)) (hbB : ∀ n < N, ∀ ω, |b n ω| ≤ Bd)
    (hm : ∀ n < N, Measurable[G n] (m n)) (hmB : ∀ n < N, ∀ ω, |m n ω| ≤ Bd)
    (hη : ∀ n < N, Measurable[G (n + 1)] (η n))
    (hrange : ∀ n < N, ∀ᵐ ω ∂μ, m n ω ≤ η n ω ∧ η n ω ≤ m n ω + 2)
    (hmean : ∀ n < N, ∀ Y : Ω → ℝ, Measurable[G n] Y → (∃ C, ∀ ω, |Y ω| ≤ C) →
      ∫ ω, Y ω * η n ω ∂μ = 0)
    (lam ℓ : ℝ) (hlam : 0 < lam) :
    μ {ω | lam / 2 * ∑ n ∈ Finset.range N, b n ω ^ 2 + ℓ / lam <
        ∑ n ∈ Finset.range N, b n ω * η n ω} ≤ ENNReal.ofReal (Real.exp (-ℓ)) := by sorry

end FoundationsRL.LSVI
