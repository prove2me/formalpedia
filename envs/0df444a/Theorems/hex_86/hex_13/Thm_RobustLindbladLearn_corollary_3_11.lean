-- Prove2me | Theorems.hex_86.hex_13.Thm_RobustLindbladLearn_corollary_3_11
-- name    : RobustLindbladLearn.corollary_3_11
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:19.052848+00:00
-- url     : https://prove2.me/theorems/861374d0-eff0-5abf-a099-127340600643
-- title:
--   Corollary 3.11 — supplied-candidate recursion: error ε_χ + D_Ω ε_L, O_k(|Ω|) time, Õ_k(ᾱ²D_Ω²ε_χ^{−2}log(|Ω|/δ)) samples
-- statement:
--   Corollary 3.11, arXiv:2606.23652v2, p. 24. Fix k ≥ 1. (deterministic) Let Ω ⊆ I°_k contain every index with |χ_{P,Q}| > τ and satisfy τ + D_Ω ρ_Ω ≤ ε_χ. With ε_L-accurate local PTM estimates, the supplied-candidate recursion (restricted to the diagonal-extension graph of Ω, χ̂ = 0 off Ω) satisfies |χ̂_{P,Q} − χ_{P,Q}| ≤ ε_χ + D_Ω ε_L for all (P,Q) ∈ I°_k, and the estimators (9) satisfy the same bound for G and h (the proof's constant 1 in O(ε_χ + D_Ω ε_L)). Once Ω is given, the recursion queries at most C|Ω| PTM entries and is a straight-line program of at most C|Ω| operations. (sampling) There is C such that for every n ≥ 1, ᾱ > 0, ε_χ > 0, δ ∈ (0, 1) and supplied Ω, a protocol with N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C samples and times in [0, (4ᾱk)^{−1}] outputs, for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ satisfying the candidate assumptions for some τ, with probability at least 1 − δ estimates whose entries of χ̂, Ĝ and ĥ all have error at most 2ε_χ (ε_L = ε_χ/D_Ω; O(ε_χ) read with the proof's constant).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω|) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: |χ̂ − χ| = O(ε_χ + D_Ω ε_L) → |χ̂ − χ| ≤ ε_χ + D_Ω ε_L (also for G and h); reason: the constant 1 of the proof (p. 24)
--   - reading: entrywise error O(ε_χ) → entrywise error at most 2ε_χ; reason: the constant that Corollary 3.11's proof gives at ε_L = ε_χ/D_Ω (error ε_χ + D_Ω ε_L)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.11, p. 24

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.11, arXiv:2606.23652v2, p. 24. Fix `k ≥ 1`.
(deterministic) Let `Ω ⊆ I°_k` contain every index with `|χ_{P,Q}| > τ` and satisfy
`τ + D_Ω ρ_Ω ≤ ε_χ`. With `ε_L`-accurate local PTM estimates, the supplied-candidate recursion
(restricted to the diagonal-extension graph of `Ω`, `χ̂ = 0` off `Ω`) satisfies
`|χ̂_{P,Q} − χ_{P,Q}| ≤ ε_χ + D_Ω ε_L` for all `(P,Q) ∈ I°_k`, and the estimators (9) satisfy the
same bound for `G` and `h` (the proof's constant `1` in `O(ε_χ + D_Ω ε_L)`). Once `Ω` is given, the
recursion queries at most `C|Ω|` PTM entries and is a straight-line program of at most `C|Ω|`
operations.
(sampling) There is `C` such that for every `n ≥ 1`, `ᾱ > 0`, `ε_χ > 0`, `δ ∈ (0, 1)` and supplied
`Ω`, a protocol with `N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C` samples and times
in `[0, (4ᾱk)^{−1}]` outputs, for every generator with a local-positive `k`-local decomposition of
weighted strength at most `ᾱ` satisfying the candidate assumptions for some `τ`, with probability
at least `1 − δ` estimates whose entries of `χ̂`, `Ĝ` and `ĥ` all have error at most `2ε_χ`
(`ε_L = ε_χ/D_Ω`; `O(ε_χ)` read with the proof's constant). -/
theorem corollary_3_11 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (D : Decomp n) (τ εχ εL : ℝ) (Ω : Finset (Pauli n × Pauli n)) (Lh : Arr n),
      Ω ⊆ Iok n k → OmegaT k (chi (genK k D)) τ ⊆ Ω →
      τ + (DO k Ω : ℝ) * rhoO k (chi (genK k D)) Ω ≤ εχ → PTMAcc k εL (genK k D) Lh →
      (∀ v ∈ Iok n k, ‖candRec k Ω Lh v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤ εχ + DO k Ω * εL) ∧
      CoeffClose k (εχ + DO k Ω * εL) (extract (candRec k Ω Lh)) (coeffs (genK k D))) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (Ω : Finset (Pauli n × Pauli n)), Ω ⊆ Iok n k →
        ((candQueries Ω).card : ℝ) ≤ C * Ω.card ∧
        SLPComputes (fun _ : Arr n => True) (encPTM k) decArr (ArrAgree k) (candRec k Ω)
          (C * Ω.card)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → 0 < δ → δ < 1 →
        ∀ Ω : Finset (Pauli n × Pauli n), Ω ⊆ Iok n k →
        ∃ P : Protocol n (Arr n × CoeffArray n),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * (DO k Ω : ℝ) ^ 2 / εχ ^ 2 * Real.log (2 * Ω.card / δ) *
            (Real.log (2 + abar * DO k Ω * Ω.card / εχ)) ^ C ∧
          (∃ yest : P.Record → Arr n, ∀ ρ, P.output ρ =
            (candRec k Ω (yest ρ), extract (candRec k Ω (yest ρ)))) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar → ∀ τ : ℝ, 0 < τ →
            OmegaT k (chi (genK k D)) τ ⊆ Ω →
            τ + (DO k Ω : ℝ) * rhoO k (chi (genK k D)) Ω ≤ εχ →
            1 - δ ≤ succProb P (genK k D) (fun o =>
              (∀ v ∈ Iok n k, ‖o.1 v.1 v.2 - chi (genK k D) v.1 v.2‖ ≤ 2 * εχ) ∧
              CoeffClose k (2 * εχ) o.2 (coeffs (genK k D))) := by sorry

end RobustLindbladLearn
