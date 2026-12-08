-- Prove2me | Theorems.hex_cb.hex_9e.Thm_RobustLindbladLearn_theorem_4_9
-- name    : RobustLindbladLearn.theorem_4_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:21.798565+00:00
-- url     : https://prove2.me/theorems/cb9e6bb2-51fe-5230-8478-5cb8eea7f7b7
-- title:
--   Theorem 4.9 — entrywise (Õ_k(ᾱ²ε_χ^{−2}n^{2k−2})), supplied-candidate (Õ_k(ᾱ²D_Ω²ε_χ^{−2})) and guarded (Õ_k(ᾱ²B²γ^{−2})) coefficient recovery
-- statement:
--   Theorem 4.9 (Entrywise and guarded coefficient recovery), arXiv:2606.23652v2, p. 33. Fix k ≥ 1; there is C (depending only on k) with the following three properties. (i) For every n ≥ 1, supplied ᾱ > 0 and ε_χ, δ ∈ (0, 1) there is a nonadaptive product-Pauli protocol with N ≤ C ᾱ² ε_χ^{−2} n^{2k−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C samples and at most C (log(2 + ᾱn/ε_χ))^C distinct times in [0, (4ᾱk)^{−1}] such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ, with probability at least 1 − δ, |Ĝ_{P,Q} − G_{P,Q}| ≤ ε_χ for all P, Q ≠ I with |supp P ∪ supp Q| ≤ k and |ĥ_P − h_P| ≤ ε_χ for all P ∈ P_{n,≤k} ∖ {I}. (ii) (supplied candidate) For every supplied Ω ⊆ I°_k there is a protocol with N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C samples, times in [0, (4ᾱk)^{−1}], whose output is the supplied-candidate recursion on Ω (computed by a straight-line program of at most C|Ω| operations from at most C|Ω| PTM estimates), such that for every such generator satisfying the assumptions of Corollary 3.11 for some τ > 0 (|χ_{P,Q}| > τ ⟹ (P,Q) ∈ Ω and τ + D_Ω ρ_Ω ≤ ε_χ), with probability at least 1 − δ every coefficient of Ĝ and ĥ has error at most 2ε_χ (Corollary 3.11's O(ε_χ) with its proof's constant). (iii) (guarded) For every λ > 0, 0 < γ < λ and supplied B ≥ 1 there is a protocol with N ≤ C ᾱ² B² γ^{−2} log(2n/δ) (log(2 + ᾱBn/γ))^C samples, times in [0, (4ᾱk)^{−1}], whose output is Algorithm 2 at threshold λ (a straight-line program of at most C n^k operations) such that for every such generator with D_{λ−γ} ≤ B and B ρ_{λ+γ} ≤ γ/2, with probability at least 1 − δ, Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω|, n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: supplied-candidate variant: accuracy not restated → entrywise error ≤ 2ε_χ for every coefficient of Ĝ and ĥ; reason: Corollary 3.11's O(ε_χ) with the constant its proof gives at ε_L = ε_χ/D_Ω
--   - encoding: Ω ⊆ I°_k supplied → every finite Ω ⊆ I°_k, including Ω = ∅ (zero estimate, N = 0 under log(2|Ω|/δ) = 0); reason: the source covers Ω = ∅ in the proof of Corollary 3.11
--   - encoding: B ≥ D_{λ−γ} → supplied B ≥ 1 and the hypothesis D_{λ−γ} ≤ B on the unknown generator; reason: D_{λ−γ} ≥ 1 always, so B ≥ 1 excludes nothing
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 4.9, p. 33

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 4.9 (Entrywise and guarded coefficient recovery), arXiv:2606.23652v2, p. 33. Fix
`k ≥ 1`; there is `C` (depending only on `k`) with the following three properties.
(i) For every `n ≥ 1`, supplied `ᾱ > 0` and `ε_χ, δ ∈ (0, 1)` there is a nonadaptive
product-Pauli protocol with `N ≤ C ᾱ² ε_χ^{−2} n^{2k−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C` samples and
at most `C (log(2 + ᾱn/ε_χ))^C` distinct times in `[0, (4ᾱk)^{−1}]` such that for every generator
with a local-positive `k`-local decomposition of weighted strength at most `ᾱ`, with probability
at least `1 − δ`, `|Ĝ_{P,Q} − G_{P,Q}| ≤ ε_χ` for all `P, Q ≠ I` with `|supp P ∪ supp Q| ≤ k` and
`|ĥ_P − h_P| ≤ ε_χ` for all `P ∈ P_{n,≤k} ∖ {I}`.
(ii) (supplied candidate) For every supplied `Ω ⊆ I°_k` there is a protocol with
`N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C` samples, times in
`[0, (4ᾱk)^{−1}]`, whose output is the supplied-candidate recursion on `Ω` (computed by a
straight-line program of at most `C|Ω|` operations from at most `C|Ω|` PTM estimates), such that
for every such generator satisfying the assumptions of Corollary 3.11 for some `τ > 0`
(`|χ_{P,Q}| > τ ⟹ (P,Q) ∈ Ω` and `τ + D_Ω ρ_Ω ≤ ε_χ`), with probability at least `1 − δ` every
coefficient of `Ĝ` and `ĥ` has error at most `2ε_χ` (Corollary 3.11's `O(ε_χ)` with its proof's
constant).
(iii) (guarded) For every `λ > 0`, `0 < γ < λ` and supplied `B ≥ 1` there is a protocol with
`N ≤ C ᾱ² B² γ^{−2} log(2n/δ) (log(2 + ᾱBn/γ))^C` samples, times in `[0, (4ᾱk)^{−1}]`, whose output
is Algorithm 2 at threshold `λ` (a straight-line program of at most `C n^k` operations) such that
for every such generator with `D_{λ−γ} ≤ B` and `B ρ_{λ+γ} ≤ γ/2`, with probability at least `1 − δ`,
`Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}`. -/
theorem theorem_4_9 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → εχ < 1 → 0 < δ → δ < 1 →
      ∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 / εχ ^ 2 * (n : ℝ) ^ (2 * k - 2) * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / εχ)) ^ C ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * n / εχ)) ^ C ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          1 - δ ≤ succProb P (genK k D) (fun o => CoeffClose k εχ o (coeffs (genK k D)))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → εχ < 1 → 0 < δ → δ < 1 →
      ∀ Ω : Finset (Pauli n × Pauli n), Ω ⊆ Iok n k →
      ∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (DO k Ω : ℝ) ^ 2 / εχ ^ 2 * Real.log (2 * Ω.card / δ) *
          (Real.log (2 + abar * DO k Ω * Ω.card / εχ)) ^ C ∧
        ((candQueries Ω).card : ℝ) ≤ C * Ω.card ∧
        (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = extract (candRec k Ω (yest ρ))) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k)
            (fun Lh => extract (candRec k Ω Lh)) (C * Ω.card)) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar → ∀ τ : ℝ, 0 < τ →
          OmegaT k (chi (genK k D)) τ ⊆ Ω →
          τ + (DO k Ω : ℝ) * rhoO k (chi (genK k D)) Ω ≤ εχ →
          1 - δ ≤ succProb P (genK k D) (fun o => CoeffClose k (2 * εχ) o (coeffs (genK k D)))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ abar lam γ B δ : ℝ, 0 < abar → 0 < γ → γ < lam → 1 ≤ B →
      0 < δ → δ < 1 →
      ∃ P : Protocol n (Finset (Pauli n × Pauli n) × Arr n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * B ^ 2 / γ ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * B * n / γ)) ^ C ∧
        (∃ yest : P.Record → Arr n,
          (∀ ρ, P.output ρ = (alg2Set k lam (yest ρ), alg2Est k lam (yest ρ))) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) (decSetArr k) (SetArrAgree k)
            (fun Lh => (alg2Set k lam Lh, alg2Est k lam Lh)) (C * (n : ℝ) ^ k)) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          (DO k (OmegaT k (chi (genK k D)) (lam - γ)) : ℝ) ≤ B →
          B * rhoO k (chi (genK k D)) (OmegaT k (chi (genK k D)) (lam + γ)) ≤ γ / 2 →
          1 - δ ≤ succProb P (genK k D) (fun o => OmegaT k (chi (genK k D)) (lam + γ) ⊆ o.1 ∧
            o.1 ⊆ OmegaT k (chi (genK k D)) (lam - γ))) := by sorry

end RobustLindbladLearn
