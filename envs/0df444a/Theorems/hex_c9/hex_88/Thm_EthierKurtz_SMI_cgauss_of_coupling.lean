-- Prove2me | Theorems.hex_c9.hex_88.Thm_EthierKurtz_SMI_cgauss_of_coupling
-- name    : EthierKurtz.SMI.cgauss_of_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:40:49.864275+00:00
-- url     : https://prove2.me/theorems/c988eeba-fd51-489f-b0be-59b47d1c5973
-- title:
--   From a Skorohod coupling to `ConvergesToContinuousGaussian`
-- statement:
--   Let $(X_n)$ be real càdlàg processes on $(\Omega,P)$ and $W$ a process on $(\Omega',P')$ with continuous paths whose finite-dimensional laws are centered Gaussian with covariance $v\min(s,t)$, $v\ge0$. Suppose $X_n$ converges to $W$ in the coupling sense `CouplingConverges`: there are copies $Y_n$ of $X_n$ (for large $n$) and $Y$ of $W$ on a common space such that $Y_n\to Y$ uniformly on compact time intervals almost surely.
--
--   Then $X_n$ converges to Brownian motion with variance parameter $v$ in the sense of `ConvergesToContinuousGaussian`: there is a single probability measure on (continuous path) $\times$ (sequence of càdlàg paths) whose $n$-th marginal is the law of the full path of $X_n$ for **every** $n$, whose continuous coordinate has Gaussian finite-dimensional laws with covariance $v\min(s,t)$, and under which the càdlàg paths converge to the continuous one uniformly on compacts almost surely.
--
--   The statement converts between two standard encodings of functional weak convergence to a continuous limit.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 3, Theorem 1.8 and Proposition 5.3 (conventions of `ConvergesToContinuousGaussian`)

import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_78.hex_30.Def_EthierKurtz_ConvergesToContinuousGaussian

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem cgauss_of_coupling {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → ℝ≥0 → Ω → ℝ) (hmeas : ∀ n t, Measurable (X n t))
    (hcadlag : ∀ n ω, (∀ t, ContinuousWithinAt (fun s => X n s ω) (Set.Ici t) t) ∧
      ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X n s ω) (𝓝[<] t) (𝓝 a))
    (v : ℝ) (hv : 0 ≤ v)
    {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω' → ℝ) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (fun t => W t ω))
    (hWlaw : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → ℝ≥0),
        P'.map (fun ω => WithLp.toLp 2 (fun i : ι => W (t i) ω)) =
          multivariateGaussian (0 : EuclideanSpace ℝ ι)
            (Matrix.of fun i j : ι => v * min (t i : ℝ) (t j)))
    (hcoup : BellWilliams2001.ThresholdPolicy.CouplingConverges P P'
      (fun n ω (t : ℝ) => fun _ : Fin 1 => X n t.toNNReal ω)
      (fun ω (t : ℝ) => fun _ : Fin 1 => W t.toNNReal ω)) :
    EthierKurtz.ConvergesToContinuousGaussian (fun _ : ℕ => P)
      (fun n t ω => WithLp.toLp 2 (fun _ : Fin 1 => X n t ω)) (fun t _ _ => (t : ℝ) * v) := by
  sorry

end EthierKurtz.SMI
