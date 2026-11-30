-- Prove2me | Theorems.hex_d1.hex_ec.Thm_EthierKurtz_SMI_fclt_of_fidi_modulus_tail
-- name    : EthierKurtz.SMI.fclt_of_fidi_modulus_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:36.876827+00:00
-- url     : https://prove2.me/theorems/d1ec20e1-dd82-5bfa-bc36-1f032a688314
-- title:
--   Functional convergence to Brownian motion from fidi convergence, equicontinuity and tail control
-- statement:
--   Let $(X_n)_{n\ge0}$ be real processes on one probability space $(\Omega,P)$, indexed by $t\ge0$, with measurable coordinates, right-continuous paths with left limits, $X_n(0)=0$, and $X_n(t)/(1+t)^2\to0$ almost surely as $t\to\infty$ for each $n$. Let $v\ge0$ and assume:
--
--   1. **(finite-dimensional convergence)** for all times $t_1,\dots,t_q$, $(X_n(t_i))_{i\le q}$ converges in distribution to the centered Gaussian law with covariance $v\min(t_i,t_j)$;
--   2. **(equicontinuity)** for all $T,\varepsilon,\eta>0$ there are $d>0$ and $N$ with $P(\exists s,t\le T,\ |s-t|\le d,\ |X_n(s)-X_n(t)|\ge\varepsilon)\le\eta$ for $n\ge N$;
--   3. **(tail control)** for all $\varepsilon,\eta>0$ there are $T$ and $N$ with $P(\exists t\ge T,\ |X_n(t)|\ge\varepsilon(1+t)^2)\le\eta$ for $n\ge N$.
--
--   Then $X_n$ converges to Brownian motion with variance parameter $v$ in the sense of `ConvergesToContinuousGaussian`: there is a probability measure on (continuous path) $\times$ (sequence of càdlàg paths) whose $n$-th path marginal is the law of $X_n$, whose continuous coordinate has centered Gaussian finite-dimensional laws with covariance $v\min(s,t)$, and under which the càdlàg paths converge to the continuous path uniformly on every compact time interval almost surely.
--
--   This packages the standard route from finite-dimensional convergence plus tightness to functional convergence with a continuous limit, together with the Skorohod representation.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 3, Theorems 7.8 and 10.2 (convergence in D from fidi convergence and tightness; continuous limits) combined with Skorohod representation (Ch. 3, Theorem 1.8)

import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem fclt_of_fidi_modulus_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (hzero : ∀ n ω, X n 0 ω = 0)
    (hgrowth : ∀ n, ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X n t ω / (1 + (t : ℝ)) ^ 2) atTop (𝓝 0))
    (v : ℝ) (hv : 0 ≤ v)
    (hfidi : ∀ (q : ℕ) (t : Fin q → ℝ≥0),
      TendstoInDistribution (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => X n (t i) ω)) atTop
        id (fun _ => P)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q))
          (Matrix.of fun i j : Fin q => v * min (t i : ℝ) (t j))))
    (hmod : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |X n s ω - X n t ω|} ≤ ENNReal.ofReal η)
    (htail : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      P {ω | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |X n t ω|} ≤ ENNReal.ofReal η) :
    ConvergesToContinuousGaussian (fun _ : ℕ => P)
      (fun n t ω => WithLp.toLp 2 (fun _ : Fin 1 => X n t ω)) (fun t _ _ => (t : ℝ) * v) := by
  sorry

end EthierKurtz.SMI
