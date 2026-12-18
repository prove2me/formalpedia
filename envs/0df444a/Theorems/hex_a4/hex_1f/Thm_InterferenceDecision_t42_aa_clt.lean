-- Prove2me | Theorems.hex_a4.hex_1f.Thm_InterferenceDecision_t42_aa_clt
-- name    : InterferenceDecision.t42_aa_clt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:40:45.369484+00:00
-- url     : https://prove2.me/theorems/a41f8c54-307f-59da-86d5-92e7fb61550c
-- title:
--   Asymptotics of the naive t-test in an A/A experiment with independent assignments
-- statement:
--   Consider an A/A experiment in which the assignments are independent of the observations. For each $N$ let $\gamma$ range over a finite set $\Gamma_N$ with probability weights $W_N(\gamma)$, and let $Y_1,\dots,Y_N$ be bounded observations ($|Y_i|\le B$) depending on $\gamma$. Let $Z_1,\dots,Z_N$ be i.i.d. Bernoulli$(a)$ with $0<a<1$, independent of $\gamma$, so the joint law of $(Z,\gamma)$ is $\mathrm{Bernoulli}(a)^{\otimes N}\otimes W_N$. Assume the first two empirical moments of the observations converge in probability:
--
--   $$\frac1N\sum_{i}Y_i\to_p m,\qquad \frac1N\sum_i Y_i^2\to_p s,$$
--
--   and put $V=s-m^2$. Then, for the difference-in-means estimator $\widehat{GTE}_N$ (5), the naive variance estimator $\widehat{Var}_N$ (6) and the t-statistic $\hat T_N$ (14):
--
--   1. $\sqrt N\,\widehat{GTE}_N\Rightarrow N\!\left(0,\dfrac{V}{a(1-a)}\right)$;
--   2. $N\,\widehat{Var}_N\to_p \dfrac{V}{a(1-a)}$;
--   3. if $V>0$, then $\hat T_N\Rightarrow N(0,1)$.
--
--   Note $\frac{V}{a(1-a)}=\left(\frac1a+\frac1{1-a}\right)V$, the variance of (20)-(21). This is the core of Theorem 4.2 and of Theorem A.3: in an A/A experiment the dependence between observations only enters through the limits of their empirical moments, because conditionally on the observations $\sqrt N\,\widehat{GTE}_N$ is a weighted sum of the independent assignments.
--
--   **Formalization Note** The statistics take the value $0$ where the paper leaves them undefined (an empty arm, or $\widehat{Var}_N=0$); this does not affect the limits.
-- source:
--   Johari, Li, Murthy, Weintraub, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Theorem 4.2 (p. 23), Theorem A.3 (p. 50), equations (20)-(21)

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Asymptotics of the naive A/A pipeline when assignments are independent of the observations:
under the product law `Bernoulli(a)^{⊗N} ⊗ W_N` with bounded observations whose first two empirical
moments converge in probability to `m`, `s`, the statistic `√N ĜTE_N` is asymptotically
`N(0, V/(a(1−a)))` with `V = s − m²`, `N V̂ar_N →p V/(a(1−a))`, and if `V > 0` then `T̂_N ⇒ N(0,1)`. -/
theorem t42_aa_clt {Γ : ℕ → Type*} [∀ N, Fintype (Γ N)] (W : ∀ N, Γ N → ℝ)
    (hW0 : ∀ N γ, 0 ≤ W N γ) (hW1 : ∀ N, ∑ γ, W N γ = 1)
    (Y : ∀ N, Γ N → Fin N → ℝ) (B : ℝ) (hB : ∀ N γ i, |Y N γ i| ≤ B) (m s : ℝ)
    (hm : ConvInProb W (fun N γ => (∑ i, Y N γ i) / N) m)
    (hs : ConvInProb W (fun N γ => (∑ i, Y N γ i ^ 2) / N) s)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ConvInLaw (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
        (fun N ω => Real.sqrt N * gteHat ω.1 (Y N ω.2))
        (gaussianReal 0 ((s - m ^ 2) / (a * (1 - a))).toNNReal) ∧
      ConvInProb (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
        (fun N ω => (N : ℝ) * varHat ω.1 (Y N ω.2)) ((s - m ^ 2) / (a * (1 - a))) ∧
      (0 < s - m ^ 2 →
        ConvInLaw (Ω := fun N => (Fin N → Bool) × Γ N) (fun N ω => bernWeight a ω.1 * W N ω.2)
          (fun N ω => tStat ω.1 (Y N ω.2)) (gaussianReal 0 1)) := by sorry

end InterferenceDecision
