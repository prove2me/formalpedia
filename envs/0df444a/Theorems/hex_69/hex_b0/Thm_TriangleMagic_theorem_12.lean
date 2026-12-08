-- Prove2me | Theorems.hex_69.hex_b0.Thm_TriangleMagic_theorem_12
-- name    : TriangleMagic.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:33:35.718183+00:00
-- url     : https://prove2.me/theorems/69b0ed70-c520-5708-8b7d-93619a44c8be
-- title:
--   Theorem 12: under $r_n=1/(d-1/2)$, witness detection $\le2e^{-(\sqrt{1+1/\sqrt2}-1)^2k}$ and $M$-observable detection $\le2e^{M\ln(4\sqrt Md)-(\sqrt{1/2+1/\sqrt2}-1)^2k}$
-- statement:
--   **Theorem 12.** Let $n\ge1$, $d=2^n$, and assume the minimal purity of $n$-qubit magic states is $1/(d-1/2)$ ($r_n=1/(d-1/2)$). Let $k\ge1$ and $\rho\sim\pi_{d,k}$.
--   (E13) For every magic witness $W$, $\Pr[\mathrm{Tr}(W\rho)<0]\le2\exp\!\Big(-\big(\sqrt{1+1/\sqrt2}-1\big)^2k\Big)$.
--   (E14) For every $M\ge1$ and every linear detection method with Hermitian observables $O_1,\dots,O_M$, the probability that it detects the magic of $\rho$ (no stabilizer state has the same expectation values) is at most $2\exp\!\Big(M\ln(4\sqrt M\,d)-\big(\sqrt{1/2+1/\sqrt2}-1\big)^2k\Big)$.
--
--   Differences from the source:
--   - reading: "Assume the minimal purity of magic state is arbitrarily close to $1/(d-1/2)$" → $r_n=1/(2^n-1/2)$ at the qubit number $n$; reason: as in Lemma 5
--   - reading: "any linear detection method with $M$ different observables" → `LinearDetects O ρ`: for every $\sigma\in\mathrm{STAB}_n$ some $\mathrm{Tr}(O_i\sigma)\ne\mathrm{Tr}(O_i\rho)$; reason: the paper's linear protocol detects magic when the convex set of states with the observed expectation values contains no stabilizer state (pp. 5, 15)
--   - generalization: $M$ different observables → any family $O:\mathrm{Fin}\,M\to$ Hermitian matrices (repetitions allowed); reason: a family with repetitions carries the information of $M'<M$ distinct observables and the bound is increasing in $M$, so the statement specializes to the paper's
--   - encoding: "$M\ln4\sqrt Md$" → $M\ln(4\sqrt M\cdot d)$; reason: the page image of (E14) shows the argument of $\ln$ is $4\sqrt M d$
--   - encoding: the probability $\Pr_{\rho\sim\pi_{d,k}}[\rho\in S]$ → `piProb n k S`: the measure of $\{\Psi : \mathrm{Tr}_k|\Psi\rangle\langle\Psi|\in S\}$ under the normalized Haar (surface) measure on unit vectors of $\mathbb C^{2^n}\otimes\mathbb C^k$; reason: this is the probability under $\pi_{2^n,k}$ for every measurable event and an upper bound on it otherwise, so no measurability hypothesis is added and the bound is not weakened
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 12, p. 17

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness
import Definitions.hex_b1.hex_4d.Def_TriangleMagic_RandomState

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 12** (arXiv:2512.16777v2, p. 17). Assume the minimal purity of `n`-qubit magic states is
`1/(d − 1/2)` (`d = 2ⁿ`). For `ρ ∼ π_{d,k}`: (E13) every magic witness detects magic with
probability at most `2 exp(−(√(1 + 1/√2) − 1)² k)`; (E14) every linear detection method with `M`
observables detects magic with probability at most
`2 exp(M ln(4√M d) − (√(1/2 + 1/√2) − 1)² k)`. -/
theorem theorem_12 (n : ℕ) (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (k : ℕ) (hk : 1 ≤ k) :
    (∀ W : Mat n, IsMagicWitness W →
      piProb n k {ρ | ovl W ρ < 0} ≤
        ENNReal.ofReal (2 * Real.exp (-(Real.sqrt (1 + 1 / Real.sqrt 2) - 1) ^ 2 * (k : ℝ)))) ∧
    (∀ M : ℕ, 1 ≤ M → ∀ O : Fin M → Mat n, (∀ i, (O i).IsHermitian) →
      piProb n k {ρ | LinearDetects O ρ} ≤
        ENNReal.ofReal (2 * Real.exp ((M : ℝ) * Real.log (4 * Real.sqrt M * (2 : ℝ) ^ n) -
          (Real.sqrt (1 / 2 + 1 / Real.sqrt 2) - 1) ^ 2 * (k : ℝ)))) := by sorry

end TriangleMagic
