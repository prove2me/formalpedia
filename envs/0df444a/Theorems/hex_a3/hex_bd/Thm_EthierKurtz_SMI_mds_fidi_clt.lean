-- Prove2me | Theorems.hex_a3.hex_bd.Thm_EthierKurtz_SMI_mds_fidi_clt
-- name    : EthierKurtz.SMI.mds_fidi_clt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:07.556843+00:00
-- url     : https://prove2.me/theorems/a3bd06e1-fa5c-41cc-a365-c586b30a3778
-- title:
--   Finite-dimensional CLT for partial sums of identically distributed martingale differences
-- statement:
--   Let $(D_k)_{k\ge0}$ be square-integrable, identically distributed random variables adapted to a filtration $(\mathcal F_k)$, with $E[D_0]=0$ and $E[D_{k+1}\mid\mathcal F_k]=0$ for all $k$. Suppose that for some $s\ge0$
--
--   $$
--   \frac1n\sum_{k<n}D_k^2\longrightarrow s\quad\text{in probability.}
--   $$
--
--   Then for all times $t_1,\dots,t_q\ge0$ the vectors
--
--   $$
--   \Big(\frac1{\sqrt{n+1}}\sum_{k<\lfloor (n+1)t_i\rfloor}D_k\Big)_{i\le q}
--   $$
--
--   converge in distribution to the centered Gaussian law with covariance $s\min(t_i,t_j)$. This is the finite-dimensional part of the martingale functional central limit theorem.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 1, Theorem 1.4 (finite-dimensional part); Billingsley, Convergence of Probability Measures (1968), Theorem 23.1

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem mds_fidi_clt {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (D : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (D k))
    (hL2 : ∀ k, MemLp (D k) 2 P) (hident : ∀ k, IdentDistrib (D k) (D 0) P P)
    (hmds : ∀ k, P[D (k + 1) | ℱ k] =ᵐ[P] 0) (hcent : ∫ ω, D 0 ω ∂P = 0)
    (s : ℝ) (hs : 0 ≤ s)
    (hqv : TendstoInMeasure P
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, D k ω ^ 2) atTop (fun _ => s))
    (q : ℕ) (t : Fin q → ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω => WithLp.toLp 2 (fun i : Fin q => (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t i : ℝ)⌋₊, D k ω))
      atTop id (fun _ => P) (multivariateGaussian (0 : EuclideanSpace ℝ (Fin q)) (Matrix.of fun i j : Fin q => s * min (t i : ℝ) (t j))) := by
  sorry

end EthierKurtz.SMI
