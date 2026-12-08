-- Prove2me | Theorems.hex_c9.hex_c8.Thm_RobustLindbladLearn_corollary_3_12
-- name    : RobustLindbladLearn.corollary_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:00.910395+00:00
-- url     : https://prove2.me/theorems/c9c85dbd-04ca-5ed3-9caa-6b1d36121bd4
-- title:
--   Corollary 3.12 — exact support on bounded-intersection hypergraphs: entrywise O(ε_χ) from Õ_k(ᾱ²D_{k,Δ}²ε_χ^{−2}log(|Ω_E|/δ)) samples
-- statement:
--   Corollary 3.12 (Exact support on bounded-intersection hypergraphs), arXiv:2606.23652v2, p. 25. Fix k ≥ 1. There are C (depending only on k) and C_Δ (depending only on k and Δ) such that for every n ≥ 1, every supplied collection E of regions of size at most k with intersection degree at most Δ, ᾱ > 0, ε_χ > 0 and δ ∈ (0, 1), the supplied-candidate algorithm run with Ω = Ω_E is a protocol with N ≤ C ᾱ² D_{k,Δ}² ε_χ^{−2} log(2|Ω_E|/δ) (log(2 + ᾱ D_{k,Δ} |Ω_E|/ε_χ))^C samples, D_{k,Δ} = Σ_{ℓ=0}^k ((Δ + 1)(4^k − 1))^ℓ, (in particular N ≤ C_Δ ᾱ² ε_χ^{−2} log(2|Ω_E|/δ) (log(2 + ᾱ|Ω_E|/ε_χ))^{C_Δ}), times in [0, (4ᾱk)^{−1}] and at most C|Ω_E| classical operations, such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ and exact independent-coefficient support on E (χ_{P,Q} = 0 on I°_k ∖ Ω_E), with probability at least 1 − δ all entries of G and h have error at most 2ε_χ (O(ε_χ) read with Corollary 3.11's constant).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω_E|) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: entrywise error O(ε_χ) → entrywise error at most 2ε_χ; reason: the constant that Corollary 3.11's proof gives at ε_L = ε_χ/D_Ω (error ε_χ + D_Ω ε_L)
--   - encoding: "In particular, for fixed k and bounded Δ, Õ_{k,Δ}(ᾱ²ε_χ^{−2}log(|Ω_E|/δ))" → a second bound with a constant C_Δ depending only on k and Δ; reason: D_{k,Δ} depends only on k and Δ
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.12, p. 25

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.12 (Exact support on bounded-intersection hypergraphs), arXiv:2606.23652v2, p. 25.
Fix `k ≥ 1`. There are `C` (depending only on `k`) and `C_Δ` (depending only on `k` and `Δ`) such
that for every `n ≥ 1`, every supplied collection `E` of regions of size at most `k` with
intersection degree at most `Δ`, `ᾱ > 0`, `ε_χ > 0` and `δ ∈ (0, 1)`, the supplied-candidate
algorithm run with `Ω = Ω_E` is a protocol with
`N ≤ C ᾱ² D_{k,Δ}² ε_χ^{−2} log(2|Ω_E|/δ) (log(2 + ᾱ D_{k,Δ} |Ω_E|/ε_χ))^C` samples,
`D_{k,Δ} = Σ_{ℓ=0}^k ((Δ + 1)(4^k − 1))^ℓ`, (in particular `N ≤ C_Δ ᾱ² ε_χ^{−2} log(2|Ω_E|/δ)
(log(2 + ᾱ|Ω_E|/ε_χ))^{C_Δ}`), times in `[0, (4ᾱk)^{−1}]` and at most `C|Ω_E|` classical
operations, such that for every generator with a local-positive `k`-local decomposition of weighted
strength at most `ᾱ` and exact independent-coefficient support on `E` (`χ_{P,Q} = 0` on
`I°_k ∖ Ω_E`), with probability at least `1 − δ` all entries of `G` and `h` have error at most
`2ε_χ` (`O(ε_χ)` read with Corollary 3.11's constant). -/
theorem corollary_3_12 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (CΔ : ℕ → ℝ), 0 < C ∧ (∀ Δ, 0 < CΔ Δ) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (E : Finset (Finset (Fin n))) (Δ : ℕ), (∀ e ∈ E, e.card ≤ k) →
        InterDegLE E Δ → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → 0 < δ → δ < 1 →
        ∃ P : Protocol n (CoeffArray n),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (Dkd k Δ : ℝ) ^ 2 / εχ ^ 2 *
            Real.log (2 * (OmegaE k E).card / δ) *
            (Real.log (2 + abar * Dkd k Δ * (OmegaE k E).card / εχ)) ^ C ∧
          (P.N : ℝ) ≤ CΔ Δ * abar ^ 2 / εχ ^ 2 * Real.log (2 * (OmegaE k E).card / δ) *
            (Real.log (2 + abar * (OmegaE k E).card / εχ)) ^ CΔ Δ ∧
          (∃ yest : P.Record → Arr n,
            (∀ ρ, P.output ρ = extract (candRec k (OmegaE k E) (yest ρ))) ∧
            SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k)
              (fun Lh => extract (candRec k (OmegaE k E) Lh)) (C * (OmegaE k E).card)) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar →
            (∀ v ∈ Iok n k, v ∉ OmegaE k E → chi (genK k D) v.1 v.2 = 0) →
            1 - δ ≤ succProb P (genK k D) (fun o => CoeffClose k (2 * εχ) o (coeffs (genK k D))) := by sorry

end RobustLindbladLearn
