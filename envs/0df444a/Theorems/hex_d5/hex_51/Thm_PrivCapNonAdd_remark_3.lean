-- Prove2me | Theorems.hex_d5.hex_51.Thm_PrivCapNonAdd_remark_3
-- name    : PrivCapNonAdd.remark_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:36.189045+00:00
-- url     : https://prove2.me/theorems/d5511ba9-0e49-5ab1-a911-01c53e0e47b0
-- title:
--   Remark 3 — Lemma 2's bound holds for any unitary 2-design
-- statement:
--   Let $r,s\ge1$ and let $\mu$ be a unitary 2-design on $U(\mathbb C^r\otimes\mathbb C^s)$, that is, a probability measure with $\int(U\otimes U)X(U\otimes U)^\dagger d\mu=\int(U\otimes U)X(U\otimes U)^\dagger d\mathrm{Haar}$ for every operator $X$. Then for every state $\rho$ on $\mathbb C^r\otimes\mathbb C^s$ and every orthonormal basis $\{|b_j\rangle\}$ of $\mathbb C^r$, the random variable $J$ of Lemma 2 with $U\sim\mu$ satisfies
--   $$\int H(J\mid U)\,d\mu(U)\ \ge\ \log_2r-\log_2\Big(1+\frac1s\Big)\ \ge\ \log_2r-\frac2s.$$
--
--   Differences from the source:
--   - encoding: a fixed basis {|j⟩} of C^r → the orthonormal basis of columns of an arbitrary unitary B on C^r; reason: every orthonormal basis is the column basis of a unitary; the statement quantifies over all of them
--   - reading: it is sufficient to draw U from a so-called unitary 2-design [26]; in prime power dimension the Clifford group is an example of a finite 2-design [27] → both inequalities of Lemma 2 for every probability measure μ on the unitary group whose second moment equals Haar's (entrywise); the Clifford-group example is not stated; reason: the remark's claim is that the calculation of Lemma 2 needs only the second moment; the Clifford-group fact is quoted from [27] and excluded in the plan
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Remark 3, p. 6

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Remark 3 (p. 6): the bound of Lemma 2 holds when `U` is drawn from any
unitary 2-design `μ` on `U(ℂ^r ⊗ ℂ^s)` instead of the Haar measure:
`∫ H(J|U) dμ(U) ≥ log₂ r − log₂(1 + 1/s) ≥ log₂ r − 2/s`. -/
theorem remark_3 {r s : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    [Nonempty r] [Nonempty s] (μ : Measure (Ud (r × s))) [IsProbabilityMeasure μ]
    (hμ : IsTwoDesign μ) (ρ : Matrix (r × s) (r × s) ℂ) (hρ : IsDensity ρ) (B : Ud r) :
    Real.logb 2 (Fintype.card r) - Real.logb 2 (1 + 1 / (Fintype.card s : ℝ)) ≤
        ∫ U, shannon (randMeasDist B ρ U) ∂μ ∧
      Real.logb 2 (Fintype.card r) - 2 / (Fintype.card s : ℝ) ≤
        Real.logb 2 (Fintype.card r) - Real.logb 2 (1 + 1 / (Fintype.card s : ℝ)) := by sorry

end PrivCapNonAdd
