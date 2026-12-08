-- Prove2me | Theorems.hex_d0.hex_7d.Thm_RobustLindbladLearn_corollary_4_11
-- name    : RobustLindbladLearn.corollary_4_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:09.088697+00:00
-- url     : https://prove2.me/theorems/d07d591b-e7be-5a5b-a81a-ceee45d05271
-- title:
--   Corollary 4.11 — coefficients of union-support size ≥ s₀ to entrywise ε_χ from Õ_k(ᾱ²n^{2(k−s₀)}ε_χ^{−2}log(n/δ)) samples
-- statement:
--   Corollary 4.11, arXiv:2606.23652v2, p. 34. Under the assumptions of Theorem 4.9, fix s₀ ∈ {1, …, k}. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0 and ε_χ, δ ∈ (0, 1), a protocol with N ≤ C ᾱ² n^{2(k−s₀)} ε_χ^{−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C quantum samples, times in [0, (4ᾱk)^{−1}] and O_k(n^k) classical postprocessing (a straight-line program of at most C n^k operations from the PTM estimates) learns, for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ, with probability at least 1 − δ, all Hamiltonian coordinates with wt(P) ≥ s₀ and all dissipative coordinates with |supp P ∪ supp Q| ≥ s₀ to entrywise error ε_χ. (The layer s₀ = k is the "in particular" sentence.)
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: "In particular, the layer … exactly k requires only logarithmic dependence on n" → not a separate clause; reason: the instance s₀ = k
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 4.11, p. 34

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 4.11, arXiv:2606.23652v2, p. 34. Under the assumptions of Theorem 4.9, fix
`s₀ ∈ {1, …, k}`. There is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied
`ᾱ > 0` and `ε_χ, δ ∈ (0, 1)`, a protocol with
`N ≤ C ᾱ² n^{2(k−s₀)} ε_χ^{−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C` quantum samples, times in
`[0, (4ᾱk)^{−1}]` and `O_k(n^k)` classical postprocessing (a straight-line program of at most `C n^k`
operations from the PTM estimates) learns, for every generator with a local-positive `k`-local
decomposition of weighted strength at most `ᾱ`, with probability at least `1 − δ`, all Hamiltonian
coordinates with `wt(P) ≥ s₀` and all dissipative coordinates with `|supp P ∪ supp Q| ≥ s₀` to
entrywise error `ε_χ`. (The layer `s₀ = k` is the "in particular" sentence.) -/
theorem corollary_4_11 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → εχ < 1 →
      0 < δ → δ < 1 → ∀ s0 : ℕ, 1 ≤ s0 → s0 ≤ k →
      ∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (n : ℝ) ^ (2 * (k - s0)) / εχ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / εχ)) ^ C ∧
        (∃ (post : Arr n → CoeffArray n) (yest : P.Record → Arr n),
          (∀ ρ, P.output ρ = post (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k) post
            (C * (n : ℝ) ^ k)) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          1 - δ ≤ succProb P (genK k D) (fun o =>
            (∀ P' ∈ hIdx n k, s0 ≤ weight P' → ‖o.1 P' - (coeffs (genK k D)).1 P'‖ ≤ εχ) ∧
            ∀ v ∈ GIdx n k, s0 ≤ (suppPair v.1 v.2).card →
              ‖o.2 v.1 v.2 - (coeffs (genK k D)).2 v.1 v.2‖ ≤ εχ) := by sorry

end RobustLindbladLearn
