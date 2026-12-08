-- Prove2me | Theorems.hex_ae.hex_16.Thm_RobustLindbladLearn_corollary_4_10
-- name    : RobustLindbladLearn.corollary_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:06.250774+00:00
-- url     : https://prove2.me/theorems/ae167c4a-5583-5970-bb53-f10fa788c7a9
-- title:
--   Corollary 4.10 — unconditional threshold structure learning Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ} from Õ_k(ᾱ²n^{2k−2}γ^{−2}log(n/δ)) samples
-- statement:
--   Corollary 4.10 (Unconditional threshold structure learning), arXiv:2606.23652v2, p. 33. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0, λ > 0, 0 < γ < λ and δ ∈ (0, 1), running the generic support-free estimator to uniform independent-coefficient accuracy γ and setting Ω̂_λ = {(P,Q) ∈ I°_k : |χ̂_{P,Q}| > λ} is a protocol with N ≤ C ᾱ² n^{2k−2} γ^{−2} log(2n/δ) (log(2 + ᾱn/γ))^C samples, total evolution time ≤ C ᾱ n^{2k−2} γ^{−2} log(2n/δ) (log(2 + ᾱn/γ))^C, times in [0, (4ᾱk)^{−1}] and O_k(n^k) classical postprocessing (a straight-line program of at most C n^k operations from the estimated local coefficient sums), such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ, with probability at least 1 − δ, Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 4.10, p. 33

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 4.10 (Unconditional threshold structure learning), arXiv:2606.23652v2, p. 33. Fix
`k ≥ 1`. There is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied `ᾱ > 0`,
`λ > 0`, `0 < γ < λ` and `δ ∈ (0, 1)`, running the generic support-free estimator to uniform
independent-coefficient accuracy `γ` and setting `Ω̂_λ = {(P,Q) ∈ I°_k : |χ̂_{P,Q}| > λ}` is a
protocol with `N ≤ C ᾱ² n^{2k−2} γ^{−2} log(2n/δ) (log(2 + ᾱn/γ))^C` samples, total evolution time
`≤ C ᾱ n^{2k−2} γ^{−2} log(2n/δ) (log(2 + ᾱn/γ))^C`, times in `[0, (4ᾱk)^{−1}]` and `O_k(n^k)`
classical postprocessing (a straight-line program of at most `C n^k` operations from the
estimated local coefficient sums), such that for every generator with a local-positive `k`-local
decomposition of weighted strength at most `ᾱ`, with probability at least `1 − δ`,
`Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}`. -/
theorem corollary_4_10 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar lam γ δ : ℝ, 0 < abar → 0 < γ → γ < lam →
      0 < δ → δ < 1 →
      ∃ P : Protocol n (Finset (Pauli n × Pauli n)),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (n : ℝ) ^ (2 * k - 2) / γ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / γ)) ^ C ∧
        P.TotalTimeLE (C * abar * (n : ℝ) ^ (2 * k - 2) / γ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / γ)) ^ C) ∧
        (∃ (ν : ℝ) (yest : P.Record → Arr n), 0 < ν ∧
          (∀ ρ, P.output ρ = (Iok n k).filter (fun v => lam < ‖thrInvChi k ν (yest ρ) v.1 v.2‖)) ∧
          SLPComputes (fun _ : Arr n => True) (encArr k) (decSet k) (fun a b => a = b)
            (fun y => (Iok n k).filter (fun v => lam < ‖thrInvChi k ν y v.1 v.2‖))
            (C * (n : ℝ) ^ k)) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          1 - δ ≤ succProb P (genK k D) (fun o => OmegaT k (chi (genK k D)) (lam + γ) ⊆ o ∧
            o ⊆ OmegaT k (chi (genK k D)) (lam - γ)) := by sorry

end RobustLindbladLearn
