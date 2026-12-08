-- Prove2me | Theorems.hex_57.hex_49.Thm_TriangleMagic_theorem_8
-- name    : TriangleMagic.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:53.252273+00:00
-- url     : https://prove2.me/theorems/57494cd9-cbbd-5310-a587-e21ecd462c43
-- title:
--   Theorem 8: under Conjecture 1, witness detection probability $\le e^{-c_1k}$ and $M$-observable detection probability $\le e^{M\ln(4\sqrt Md)-c_2k}$
-- statement:
--   **Theorem 8.** If Conjecture 1 is correct, then there is a constant $c_1>0$ such that for every magic witness $W$ the probability of detecting magic for $\rho\sim\pi_{d,k}$ is at most $\exp(-c_1k)$; moreover there is a constant $c_2>0$ such that the probability that the magic of $\rho$ can be detected from the expectation values of $M$ observables is at most $\exp\{M\ln(4\sqrt M\,d)-c_2k\}$. Here $d=2^n$, $n,k,M\ge1$, the constants do not depend on $n$, $k$, $M$, $W$ or the observables, and Conjecture 1 is assumed at the qubit number $n$ in question.
--
--   Differences from the source:
--   - generalization: "If Conjecture 1 is correct" (for every $d$) → Conjecture 1 at the qubit number $n$ of the sampled state; reason: a weaker hypothesis; the statement specializes to the paper's when Conjecture 1 holds for all $n$
--   - reading: "there exists a constant $c_1>0$", "a constant $c_2>0$" → $\exists c_1>0$ before $n,k,W$ and $\exists c_2>0$ before $n,k,M,O$; reason: absolute constants (trap 8)
--   - reading: "the magic of the state can be detected from the expectation values of $M$ different observables" → `LinearDetects O ρ` for Hermitian $O_1,\dots,O_M$; reason: the paper's linear protocol (pp. 5, 15)
--   - generalization: $M$ different observables → any family $O:\mathrm{Fin}\,M\to$ Hermitian matrices (repetitions allowed); reason: repetitions reduce to fewer distinct observables and the bound is increasing in $M$
--   - encoding: the probability $\Pr_{\rho\sim\pi_{d,k}}[\rho\in S]$ → `piProb n k S`: the measure of $\{\Psi : \mathrm{Tr}_k|\Psi\rangle\langle\Psi|\in S\}$ under the normalized Haar (surface) measure on unit vectors of $\mathbb C^{2^n}\otimes\mathbb C^k$; reason: this is the probability under $\pi_{2^n,k}$ for every measurable event and an upper bound on it otherwise, so no measurability hypothesis is added and the bound is not weakened
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 8, p. 5

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness
import Definitions.hex_b1.hex_4d.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 8** (arXiv:2512.16777v2, p. 5). If Conjecture 1 holds, then there is a constant
`c₁ > 0` such that every magic witness detects the magic of `ρ ∼ π_{d,k}` with probability at most
`exp(−c₁ k)`; and there is a constant `c₂ > 0` such that magic is detected from the expectation
values of `M` observables with probability at most `exp(M ln(4√M d) − c₂ k)`. Conjecture 1 is
assumed at the qubit number in question. -/
theorem theorem_8 :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → Conjecture1 n →
      ∀ W : Mat n, IsMagicWitness W →
        piProb n k {ρ | ovl W ρ < 0} ≤ ENNReal.ofReal (Real.exp (-c₁ * (k : ℝ)))) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n k M : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ M → Conjecture1 n →
      ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
        piProb n k {ρ | LinearDetects O ρ} ≤
          ENNReal.ofReal (Real.exp ((M : ℝ) * Real.log (4 * Real.sqrt M * (2 : ℝ) ^ n) -
            c₂ * (k : ℝ)))) := by sorry

end TriangleMagic
