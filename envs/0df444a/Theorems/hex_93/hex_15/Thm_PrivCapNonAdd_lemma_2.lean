-- Prove2me | Theorems.hex_93.hex_15.Thm_PrivCapNonAdd_lemma_2
-- name    : PrivCapNonAdd.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:35.117884+00:00
-- url     : https://prove2.me/theorems/9315f3ce-1eea-5df0-9e42-355de142356d
-- title:
--   Lemma 2 — $\mathbb E_UH(J|U)\ge\log r-\log(1+\frac1s)\ge\log r-\frac2s$ for a Haar-random measurement
-- statement:
--   Let $r,s\ge1$, let $\rho$ be a state on $\mathbb C^r\otimes\mathbb C^s$, let $\{|b_j\rangle\}_{j=1}^r$ be a fixed orthonormal basis of $\mathbb C^r$, and let $U$ be Haar distributed on $U(\mathbb C^r\otimes\mathbb C^s)$. Define the random variable $J$ by $\Pr\{J=j\mid U\}=\langle b_j|\operatorname{Tr}_sU\rho U^\dagger|b_j\rangle$. Then, with entropies in bits,
--   $$\mathbb E_UH(J\mid U)\ \ge\ \log_2r-\log_2\Big(1+\frac1s\Big)\ \ge\ \log_2r-\frac2s .$$
--
--   Differences from the source:
--   - encoding: a fixed basis {|j⟩} of C^r → the orthonormal basis of columns of an arbitrary unitary B on C^r; reason: every orthonormal basis is the column basis of a unitary; the statement quantifies over all of them
-- source:
--   K. Li, A. Winter, X. Zou, G.-C. Guo, The private capacity of quantum channels is not additive, arXiv:0903.4308v2, Lemma 2, p. 5

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

namespace PrivCapNonAdd

/-- arXiv:0903.4308v2, Lemma 2 (p. 5): for a state `ρ` on `ℂ^r ⊗ ℂ^s` (`r, s ≥ 1`), a fixed
orthonormal basis `{|b_j⟩}` of `ℂ^r` (the columns of the unitary `B`) and a Haar-distributed
`U ∈ U(ℂ^r ⊗ ℂ^s)`, with `Pr{J = j | U} = ⟨b_j| Tr_s UρU† |b_j⟩`:
`𝔼_U H(J|U) ≥ log₂ r − log₂(1 + 1/s) ≥ log₂ r − 2/s`. -/
theorem lemma_2 {r s : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    [Nonempty r] [Nonempty s] (ρ : Matrix (r × s) (r × s) ℂ) (hρ : IsDensity ρ) (B : Ud r) :
    Real.logb 2 (Fintype.card r) - Real.logb 2 (1 + 1 / (Fintype.card s : ℝ)) ≤
        ∫ U, shannon (randMeasDist B ρ U) ∂haarU (r × s) ∧
      Real.logb 2 (Fintype.card r) - 2 / (Fintype.card s : ℝ) ≤
        Real.logb 2 (Fintype.card r) - Real.logb 2 (1 + 1 / (Fintype.card s : ℝ)) := by sorry

end PrivCapNonAdd
