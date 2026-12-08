-- Prove2me | Theorems.hex_a9.hex_d1.Thm_RobustLindbladLearn_corollary_3_13
-- name    : RobustLindbladLearn.corollary_3_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:07.857381+00:00
-- url     : https://prove2.me/theorems/a9d15227-4784-5657-9ef0-6c28e8015a33
-- title:
--   Corollary 3.13 — exact unknown-support recovery on a gapped bounded-intersection hypergraph from Õ_k(ᾱ²B_{k,Δ}²γ^{−2}log(n/δ)) samples
-- statement:
--   Corollary 3.13 (Exact unknown-support recovery on a gapped bounded-intersection hypergraph), arXiv:2606.23652v2, p. 25. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0, known Δ, λ > 0, 0 < γ < λ and δ ∈ (0, 1), the guarded algorithm is a protocol with N ≤ C ᾱ² B_{k,Δ}² γ^{−2} log(2n/δ) (log(2 + ᾱ B_{k,Δ} n/γ))^C quantum samples, total evolution time ≤ C ᾱ B_{k,Δ}² γ^{−2} log(2n/δ) (log(2 + ᾱ B_{k,Δ} n/γ))^C, times in [0, (4ᾱk)^{−1}] and at most C n^k classical operations, B_{k,Δ} = Σ_{ℓ=0}^k ((Δ + 1)(4^k − 1))^ℓ, such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ whose support is described by some (unknown) hypergraph of regions of size at most k with intersection degree at most Δ, and whose nonzero coefficients all have absolute value greater than λ + γ, with probability at least 1 − δ the output is the exact support Ω* = {(P,Q) ∈ I°_k : χ_{P,Q} ≠ 0}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: "there exists an unknown k-local hypergraph of intersection degree ≤ Δ describing the support" → ∃ E (regions of size ≤ k, intersection degree ≤ Δ) with χ = 0 on I°_k ∖ Ω_E; reason: definition of Corollary 3.12
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.13, p. 25

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.13 (Exact unknown-support recovery on a gapped bounded-intersection hypergraph),
arXiv:2606.23652v2, p. 25. Fix `k ≥ 1`. There is `C` (depending only on `k`) such that for every
`n ≥ 1`, supplied `ᾱ > 0`, known `Δ`, `λ > 0`, `0 < γ < λ` and `δ ∈ (0, 1)`, the guarded algorithm
is a protocol with `N ≤ C ᾱ² B_{k,Δ}² γ^{−2} log(2n/δ) (log(2 + ᾱ B_{k,Δ} n/γ))^C` quantum samples,
total evolution time `≤ C ᾱ B_{k,Δ}² γ^{−2} log(2n/δ) (log(2 + ᾱ B_{k,Δ} n/γ))^C`, times in
`[0, (4ᾱk)^{−1}]` and at most `C n^k` classical operations,
`B_{k,Δ} = Σ_{ℓ=0}^k ((Δ + 1)(4^k − 1))^ℓ`, such that for every generator with a local-positive
`k`-local decomposition of weighted strength at most `ᾱ` whose support is described by some
(unknown) hypergraph of regions of size at most `k` with intersection degree at most `Δ`, and
whose nonzero coefficients all have absolute value greater than `λ + γ`, with probability at least
`1 − δ` the output is the exact support `Ω* = {(P,Q) ∈ I°_k : χ_{P,Q} ≠ 0}`. -/
theorem corollary_3_13 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (abar : ℝ) (Δ : ℕ) (lam γ δ : ℝ), 0 < abar →
      0 < γ → γ < lam → 0 < δ → δ < 1 →
      ∃ P : Protocol n (Finset (Pauli n × Pauli n)),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (Dkd k Δ : ℝ) ^ 2 / γ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * Dkd k Δ * n / γ)) ^ C ∧
        P.TotalTimeLE (C * abar * (Dkd k Δ : ℝ) ^ 2 / γ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * Dkd k Δ * n / γ)) ^ C) ∧
        (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = alg2Set k lam (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) (decSetArr k) (SetArrAgree k)
            (fun Lh => (alg2Set k lam Lh, alg2Est k lam Lh)) (C * (n : ℝ) ^ k)) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          (∃ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card ≤ k) ∧ InterDegLE E Δ ∧
            ∀ v ∈ Iok n k, v ∉ OmegaE k E → chi (genK k D) v.1 v.2 = 0) →
          (∀ v ∈ Iok n k, chi (genK k D) v.1 v.2 ≠ 0 → lam + γ < ‖chi (genK k D) v.1 v.2‖) →
          1 - δ ≤ succProb P (genK k D)
            (fun o => o = (Iok n k).filter (fun v => chi (genK k D) v.1 v.2 ≠ 0)) := by sorry

end RobustLindbladLearn
