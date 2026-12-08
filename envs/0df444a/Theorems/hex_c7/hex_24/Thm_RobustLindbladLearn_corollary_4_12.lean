-- Prove2me | Theorems.hex_c7.hex_24.Thm_RobustLindbladLearn_corollary_4_12
-- name    : RobustLindbladLearn.corollary_4_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:26.208708+00:00
-- url     : https://prove2.me/theorems/c724fefc-bcb1-548d-a3cb-240a09435e9d
-- title:
--   Corollary 4.12 — Hamiltonian specialization: all h_P to entrywise ε_h from Õ_k(ᾱ²ε_h^{−2}log(n/δ)) samples
-- statement:
--   Corollary 4.12 (Hamiltonian specialization), arXiv:2606.23652v2, p. 34. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0, ε_h > 0 and δ ∈ (0, 1), a protocol with N ≤ C ᾱ² ε_h^{−2} log(2n/δ) (log(2 + ᾱ/ε_h))^C samples, total evolution time ≤ C ᾱ ε_h^{−2} log(2n/δ) (log(2 + ᾱ/ε_h))^C, times in [0, (4ᾱk)^{−1}] (time window read from the model) and O_k(n^k) classical output time (the local Fierz estimator ĥ_P = (i/2)(χ̂_{P,I} − χ̂_{I,P}), a straight-line program of at most C n^k operations), such that for every Hamiltonian generator L = −i[H, ·], H = Σ_{P ∈ P_{n,≤k} ∖ {I}} h_P P with 2‖h‖_{loc,1} ≤ ᾱ, with probability at least 1 − δ, |ĥ_P − h_P| ≤ ε_h for all P ∈ P_{n,≤k} ∖ {I}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: time window not printed → times in [0, (4ᾱk)^{−1}]; reason: the model of p. 3; Lemma 4.1 gives weighted strength ≤ 2‖h‖_{loc,1} ≤ ᾱ
--   - encoding: H = Σ_{P∈P_{n,≤k}∖{I}} h_P P, 2‖h‖_{loc,1} ≤ ᾱ → real h vanishing off P°_{≤k}, 2·locNorm k (h, 0) ≤ ᾱ, L = hamSuper H; reason: same objects
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 4.12, p. 34

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 4.12 (Hamiltonian specialization), arXiv:2606.23652v2, p. 34. Fix `k ≥ 1`. There is
`C` (depending only on `k`) such that for every `n ≥ 1`, supplied `ᾱ > 0`, `ε_h > 0` and
`δ ∈ (0, 1)`, a protocol with `N ≤ C ᾱ² ε_h^{−2} log(2n/δ) (log(2 + ᾱ/ε_h))^C` samples, total
evolution time `≤ C ᾱ ε_h^{−2} log(2n/δ) (log(2 + ᾱ/ε_h))^C`, times in `[0, (4ᾱk)^{−1}]` (time window
read from the model) and `O_k(n^k)` classical output time (the local Fierz estimator
`ĥ_P = (i/2)(χ̂_{P,I} − χ̂_{I,P})`, a straight-line program of at most `C n^k` operations), such
that for every Hamiltonian generator `L = −i[H, ·]`, `H = Σ_{P ∈ P_{n,≤k} ∖ {I}} h_P P` with
`2‖h‖_{loc,1} ≤ ᾱ`, with probability at least `1 − δ`, `|ĥ_P − h_P| ≤ ε_h` for all
`P ∈ P_{n,≤k} ∖ {I}`. -/
theorem corollary_4_12 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar εh δ : ℝ, 0 < abar → 0 < εh → 0 < δ → δ < 1 →
      ∃ P : Protocol n (Pauli n → ℂ),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 / εh ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar / εh)) ^ C ∧
        P.TotalTimeLE (C * abar / εh ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar / εh)) ^ C) ∧
        (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = hamEst (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) decHam
            (fun a b => ∀ P' ∈ hIdx n k, a P' = b P') hamEst (C * (n : ℝ) ^ k)) ∧
        ∀ h : Pauli n → ℝ, (∀ P', P' ∉ hIdx n k → h P' = 0) →
          2 * locNorm k ((fun P' => ((h P' : ℝ) : ℂ)), fun _ _ => 0) ≤ abar →
          1 - δ ≤ succProb P (hamSuper (∑ P' ∈ hIdx n k, ((h P' : ℝ) : ℂ) • pm P'))
            (fun o => ∀ P' ∈ hIdx n k, ‖o P' - h P'‖ ≤ εh) := by sorry

end RobustLindbladLearn
