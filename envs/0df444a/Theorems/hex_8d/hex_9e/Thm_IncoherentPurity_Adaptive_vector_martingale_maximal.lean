-- Prove2me | Theorems.hex_8d.hex_9e.Thm_IncoherentPurity_Adaptive_vector_martingale_maximal
-- name    : IncoherentPurity.Adaptive.vector_martingale_maximal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:00:50.789072+00:00
-- url     : https://prove2.me/theorems/8d9ea38a-6936-5807-913c-05880dd1faae
-- title:
--   Doob L2 maximal inequality for vector martingales
-- statement:
--   **Doob's $L^2$ maximal inequality for a vector martingale with bounded increments.**
--
--   Let $(X,\mathcal F,\mu)$ be a probability space with a filtration $(\mathcal F_t)$. Let $a_t:X\to\mathbb R^m$ be increments such that:
--
--   1. $a_t$ is $\mathcal F_{t+1}$-measurable;
--   2. $|a_t|\le\delta$ everywhere;
--   3. for $t<N$, every coordinate of $a_t$ has conditional expectation $0$ given $\mathcal F_t$.
--
--   Set $K_t=\sum_{s<t}a_s$. Then for every $\lambda>0$,
--   $$\mu\Bigl(\max_{t\le N}|K_t|^2>\lambda^2\Bigr)\le\frac{N\delta^2}{\lambda^2}.$$
--
--   This is used to control the running sum of the tilt increments of an adaptive protocol in Chen–Huang–Li–Liu's lower bound for mixedness testing.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.8 and Claim 6.9 (pp.16-17, 21-22)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Lemma 6.8 and Claim 6.9 (pp.16–17, 21–22): Doob's `L²` maximal inequality for the
vector martingale `K_t = Σ_{s<t} a_s` with bounded, conditionally centred increments. -/
theorem vector_martingale_maximal {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X) (hF : ∀ t, F t ≤ mX) (hmono : Monotone F)
    (m N : ℕ) (a : ℕ → X → Vec m) (δ : ℝ)
    (ham : ∀ t i, Measurable[F (t + 1)] (fun x => a t x i))
    (hbdd : ∀ t x, normSq (a t x) ≤ δ ^ 2)
    (hmean : ∀ t, t < N → ∀ i, condExp (F t) μ (fun x => a t x i) =ᵐ[μ] 0)
    (lam : ℝ) (hlam : 0 < lam) :
  μ {x | ∃ t ≤ N, lam ^ 2 < normSq (∑ s ∈ Finset.range t, a s x)} ≤
    ENNReal.ofReal ((N : ℝ) * δ ^ 2 / lam ^ 2) := by
  sorry

end IncoherentPurity.Adaptive
