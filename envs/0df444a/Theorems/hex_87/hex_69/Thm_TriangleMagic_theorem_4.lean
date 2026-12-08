-- Prove2me | Theorems.hex_87.hex_69.Thm_TriangleMagic_theorem_4
-- name    : TriangleMagic.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:42.214369+00:00
-- url     : https://prove2.me/theorems/8769a1fb-778d-55a7-b35e-5feca9569a32
-- title:
--   Theorem 4: a random state from $\pi_{2^n,k}$ is single-copy reducible to single-qubit magic (needed for single-qubit distillation to $T$) with probability $\le\exp(c_1n^2-c_2k)$
-- statement:
--   **Theorem 4.** There are constants $c_1,c_2>0$ such that for all $n\ge1$ and $k\ge1$, if $\rho\sim\pi_{2^n,k}$, then the probability that $\rho$ can be reduced to a single-qubit magic state by stabilizer operations with post-selection — the necessary condition for any single-qubit magic distillation protocol to distil $\rho$ into a $T$ state — is at most $\exp(c_1n^2-c_2k)$.
--
--   Differences from the source:
--   - generalization: the event "$\rho$ can be distilled into single-qubit $T$ state by some single-qubit magic distillation protocol" → the larger event `Convertible ρ` (some stabilizer protocol with post-selection maps $\rho$ to single-qubit magic); reason: the paper itself bounds this event (p. 4: a single-qubit protocol "can be useful only if the state can be reduced to a single-qubit magic state by stabilizer operations"; p. 16: "$e^{O(n^2-k)}$ is also the upper bound for single-qubit magic distillation protocols being useful, thus proving Theorem 4"); a bound on the larger event implies the printed one
--   - reading: "$c_1$ and $c_2$ are constants" → $\exists\,c_1,c_2>0$ quantified before $n$ and $k$; reason: absolute constants; $c_2>0$ because $c_2\le0$ makes the bound trivial and contradicts "fails with overwhelming probability" (p. 4)
--   - encoding: the probability $\Pr_{\rho\sim\pi_{d,k}}[\rho\in S]$ → `piProb n k S`: the measure of $\{\Psi : \mathrm{Tr}_k|\Psi\rangle\langle\Psi|\in S\}$ under the normalized Haar (surface) measure on unit vectors of $\mathbb C^{2^n}\otimes\mathbb C^k$; reason: this is the probability under $\pi_{2^n,k}$ for every measurable event and an upper bound on it otherwise, so no measurability hypothesis is added and the bound is not weakened
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 4, p. 4

import Mathlib
import Definitions.hex_76.hex_74.Def_TriangleMagic_Protocol
import Definitions.hex_b1.hex_4d.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 4** (arXiv:2512.16777v2, p. 4). There are constants `c₁, c₂ > 0` such that for all
`n, k ≥ 1`, a state `ρ ∼ π_{2ⁿ,k}` can be reduced to a single-qubit magic state by stabilizer
operations — the necessary condition for any single-qubit magic distillation protocol to distil
it into `|T⟩` — with probability at most `exp(c₁ n² − c₂ k)`. -/
theorem theorem_4 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      piProb n k {ρ | Convertible ρ} ≤
        ENNReal.ofReal (Real.exp (c₁ * (n : ℝ) ^ 2 - c₂ * (k : ℝ))) := by sorry

end TriangleMagic
