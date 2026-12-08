-- Prove2me | Theorems.hex_4a.hex_77.Thm_TriangleMagic_theorem_11
-- name    : TriangleMagic.theorem_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:46.730506+00:00
-- url     : https://prove2.me/theorems/4a775053-a979-5e6e-86d0-3dc104754540
-- title:
--   Theorem 11: a random state from $\pi_{2^n,k}$ is detected by the Triangle Criterion with probability $\le\exp(c_1n^2-c_2k)$
-- statement:
--   **Theorem 11.** There are constants $c_1,c_2>0$ such that for all $n\ge1$ and $k\ge1$, the probability that $\rho\sim\pi_{2^n,k}$ is detected by the Triangle Criterion is at most $\exp(c_1n^2-c_2k)$ (the paper's $e^{O(n^2-k)}$).
--
--   Differences from the source:
--   - reading: "upper bounded by $e^{O(n^2-k)}$" → $\exp(c_1n^2-c_2k)$ with absolute $c_1,c_2>0$ quantified before $n,k$; reason: the form printed in Theorem 4 and supplied by the proof (union bound over the witnesses counted in (A9) times Fact 1)
--   - encoding: the probability $\Pr_{\rho\sim\pi_{d,k}}[\rho\in S]$ → `piProb n k S`: the measure of $\{\Psi : \mathrm{Tr}_k|\Psi\rangle\langle\Psi|\in S\}$ under the normalized Haar (surface) measure on unit vectors of $\mathbb C^{2^n}\otimes\mathbb C^k$; reason: this is the probability under $\pi_{2^n,k}$ for every measurable event and an upper bound on it otherwise, so no measurability hypothesis is added and the bound is not weakened
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 11, p. 16

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion
import Definitions.hex_b1.hex_4d.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 11** (arXiv:2512.16777v2, p. 16). There are constants `c₁, c₂ > 0` such that for all
`n, k ≥ 1`, a state `ρ ∼ π_{2ⁿ,k}` is detected by the Triangle Criterion with probability at most
`exp(c₁ n² − c₂ k)` (the paper's `e^{O(n² − k)}`). -/
theorem theorem_11 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      piProb n k {ρ | TriangleDetected ρ} ≤
        ENNReal.ofReal (Real.exp (c₁ * (n : ℝ) ^ 2 - c₂ * (k : ℝ))) := by sorry

end TriangleMagic
