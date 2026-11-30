-- Prove2me | Theorems.hex_7b.hex_c7.Thm_EthierKurtz_SMI_canon_condExp_shift
-- name    : EthierKurtz.SMI.canon_condExp_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:35:59.891482+00:00
-- url     : https://prove2.me/theorems/7bc7949d-a9fd-4057-892e-b9b2199ca7f8
-- title:
--   Shift covariance of conditional expectations on the canonical path space
-- statement:
--   Let $\mu$ be a shift-invariant probability measure on $\mathbb R^{\mathbb Z}$, $\theta^k$ the $k$-fold shift $(\theta^kx)_i=x_{i+k}$, and $\mathcal F_j=\sigma(x_i:i\le j)$. For $k\in\mathbb N$, $j\in\mathbb Z$ and $g\in L^1(\mu)$,
--
--   $$
--   E_\mu\big[g\circ\theta^k\,\big|\,\mathcal F_{j+k}\big]=E_\mu\big[g\,\big|\,\mathcal F_j\big]\circ\theta^k\qquad\mu\text{-a.s.}
--   $$
--
--   This expresses that conditional expectations given the past are covariant under time shifts, so that quantities such as $E|X_kE[X_l\mid\mathcal F_k]|$ depend only on $l-k$.
-- source:
--   Standard consequence of shift invariance; auxiliary to Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_condExp_shift (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
    (k : ℕ) (j : ℤ) (g : (ℤ → ℝ) → ℝ) (hg : Integrable g μ) :
    μ[fun x => g (fun i => x (i + k)) |
        ⨆ i : {i : ℤ // i ≤ j + k}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance]
      =ᵐ[μ] fun x => (μ[g |
        ⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance])
          (fun i => x (i + k)) := by
  sorry

end EthierKurtz.SMI
