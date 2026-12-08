-- Prove2me | Theorems.hex_c9.hex_35.Thm_RobustLindbladLearn_corollary_4_7
-- name    : RobustLindbladLearn.corollary_4_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:36.362956+00:00
-- url     : https://prove2.me/theorems/c935b1f5-0168-5b0a-bcc8-76fc0f1439de
-- title:
--   Corollary 4.7 — generic support-free coefficient recovery from Õ_k(ᾱ²n^{2k−2}ε^{−2}log(n/δ)) samples
-- statement:
--   Corollary 4.7 (Generic support-free coefficient recovery), arXiv:2606.23652v2, p. 32. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0, ε > 0 and δ ∈ (0, 1) there is a nonadaptive product-Pauli protocol with N ≤ C ᾱ² n^{2k−2} ε^{−2} log(2n/δ) (log(2 + ᾱn/ε))^C samples, total evolution time ≤ C ᾱ n^{2k−2} ε^{−2} log(2n/δ) (log(2 + ᾱn/ε))^C, times in [0, (4ᾱk)^{−1}] and a coefficient scan and inversion of at most C n^k operations, such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ (no degree, sparsity, support, coefficient-gap or tail promise), with probability at least 1 − δ, ‖χ̂ − χ‖_{loc,1} ≤ ε and ‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε (and every independent coefficient has error at most ε).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 4.7, p. 32

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 4.7 (Generic support-free coefficient recovery), arXiv:2606.23652v2, p. 32. Fix
`k ≥ 1`. There is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied `ᾱ > 0`,
`ε > 0` and `δ ∈ (0, 1)` there is a nonadaptive product-Pauli protocol with
`N ≤ C ᾱ² n^{2k−2} ε^{−2} log(2n/δ) (log(2 + ᾱn/ε))^C` samples, total evolution time
`≤ C ᾱ n^{2k−2} ε^{−2} log(2n/δ) (log(2 + ᾱn/ε))^C`, times in `[0, (4ᾱk)^{−1}]` and a coefficient
scan and inversion of at most `C n^k` operations, such that for every generator with a
local-positive `k`-local decomposition of weighted strength at most `ᾱ` (no degree, sparsity,
support, coefficient-gap or tail promise), with probability at least `1 − δ`,
`‖χ̂ − χ‖_{loc,1} ≤ ε` and `‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε` (and every independent coefficient has
error at most `ε`). -/
theorem corollary_4_7 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar ε δ : ℝ, 0 < abar → 0 < ε → 0 < δ → δ < 1 →
      ∃ P : Protocol n (Arr n × CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (n : ℝ) ^ (2 * k - 2) / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / ε)) ^ C ∧
        P.TotalTimeLE (C * abar * (n : ℝ) ^ (2 * k - 2) / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / ε)) ^ C) ∧
        (∀ D : Decomp n, alphaD k D ≤ abar →
          1 - δ ≤ succProb P (genK k D) (fun o => LocAcc k ε o (chi (genK k D)))) ∧
        ∃ (ν : ℝ) (yest : P.Record → Arr n), 0 < ν ∧ (∀ ρ, P.output ρ = thrInvert k ν (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encArr k) decChiCoeff (ChiCoeffAgree k)
            (thrInvert k ν) (C * (n : ℝ) ^ k) := by sorry

end RobustLindbladLearn
