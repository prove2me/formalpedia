-- Prove2me | Theorems.hex_7a.hex_df.Thm_RobustLindbladLearn_proposition_6_1
-- name    : RobustLindbladLearn.proposition_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:56.51895+00:00
-- url     : https://prove2.me/theorems/7adfc670-d407-52fb-9064-473a3e800f31
-- title:
--   Proposition 6.1 — model-misspecified learning: errors ε_χ + O(n^{k−1}polylog·opt) (generic) and ε_χ + O(D_Ω polylog·opt_{Ω,τ}) (supplied candidate)
-- statement:
--   Proposition 6.1 (Model-misspecified Lindbladian learning), arXiv:2606.23652v2, p. 37. Fix k ≥ 1; there is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0 and ε_χ, δ ∈ (0, 1): (generic) a nonadaptive product-Pauli protocol with N ≤ C ᾱ² ε_χ^{−2} n^{2k−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C samples and at most C (log(2 + ᾱn/ε_χ))^C distinct times in [0, (4ᾱk)^{−1}] satisfies, for every Lindbladian L on n qubits (not necessarily local) and every best-fitting L* = L_{h*,G*} ∈ L_{k,ᾱ} attaining opt = opt(L; L_{k,ᾱ}) = ‖L − L*‖_⋄, with probability at least 1 − δ: |Ĝ_{P,Q} − G*_{P,Q}| ≤ ε_χ + C n^{k−1} (log(2 + ᾱn/ε_χ))^C opt for all P, Q ≠ I with |supp P ∪ supp Q| ≤ k and the same bound for |ĥ_P − h*_P|, P ∈ P_{n,≤k} ∖ {I}; (supplied candidate) for every supplied Ω ⊆ I°_k and τ > 0, a protocol with N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C samples, times in [0, (4ᾱk)^{−1}] and O_k(|Ω|) classical postprocessing satisfies, for every Lindbladian L and every L*_{Ω,τ} ∈ L_{k,ᾱ,Ω,τ} attaining opt_{Ω,τ} with τ + D_Ω ρ_Ω(L*_{Ω,τ}) ≤ ε_χ/2, with probability at least 1 − δ, errors against (h*_{Ω,τ}, G*_{Ω,τ}) at most ε_χ + C D_Ω (log(2 + ᾱ D_Ω/ε_χ))^C opt_{Ω,τ}. Reading: the printed polylog(n/ε_χ) and polylog(D_Ω/ε_χ) are read with ᾱ in the argument.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - encoding: diamond norm ‖·‖⋄ → the published diamond (supremum of ‖(T ⊗ id)(X)‖₁/‖X‖₁ with an ancilla of the system dimension); reason: an ancilla of the system dimension attains the completely bounded trace norm; same value
--   - encoding: any Lindbladian generator L → IsLindbladian L: e^{tL} completely positive (published IsCP) and trace preserving for all t ≥ 0; reason: a GKSL generator is the generator of a CPTP semigroup; same instances
--   - encoding: a best-fitting generator attaining the infimum (opt, opt_{Ω,τ}, opt^{d'}_loc) → an arbitrary minimizer L* of the class (hypothesis: its value is ≤ that of every member), with opt its value; reason: the paper asserts attainment and states the bounds for such a minimizer; same instances
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: polylog factors in B/γ and n (resp. polylog(n/ε_χ), polylog(D_Ω/ε_χ)) → polylog argument including ᾱ; reason: the proof's interpolation degree depends on log ᾱ and the paper assumes ᾱ = O(1) (p. 3) (S10)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω|) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: O(n^{k−1} polylog(n/ε_χ) opt), O(D_Ω polylog(D_Ω/ε_χ) opt_{Ω,τ}) → C n^{k−1}(log(2 + ᾱn/ε_χ))^C·opt and C D_Ω (log(2 + ᾱD_Ω/ε_χ))^C·opt_{Ω,τ} with the protocol's constant C; reason: O-constants depend only on k (S4)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Proposition 6.1, p. 37

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Proposition 6.1 (Model-misspecified Lindbladian learning), arXiv:2606.23652v2, p. 37. Fix
`k ≥ 1`; there is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied `ᾱ > 0` and
`ε_χ, δ ∈ (0, 1)`:
(generic) a nonadaptive product-Pauli protocol with
`N ≤ C ᾱ² ε_χ^{−2} n^{2k−2} log(2n/δ) (log(2 + ᾱn/ε_χ))^C` samples and at most
`C (log(2 + ᾱn/ε_χ))^C` distinct times in `[0, (4ᾱk)^{−1}]` satisfies, for every Lindbladian `L` on
`n` qubits (not necessarily local) and every best-fitting `L* = L_{h*,G*} ∈ L_{k,ᾱ}` attaining
`opt = opt(L; L_{k,ᾱ}) = ‖L − L*‖_⋄`, with probability at least `1 − δ`:
`|Ĝ_{P,Q} − G*_{P,Q}| ≤ ε_χ + C n^{k−1} (log(2 + ᾱn/ε_χ))^C opt` for all `P, Q ≠ I` with
`|supp P ∪ supp Q| ≤ k` and the same bound for `|ĥ_P − h*_P|`, `P ∈ P_{n,≤k} ∖ {I}`;
(supplied candidate) for every supplied `Ω ⊆ I°_k` and `τ > 0`, a protocol with
`N ≤ C ᾱ² D_Ω² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ D_Ω |Ω|/ε_χ))^C` samples, times in
`[0, (4ᾱk)^{−1}]` and `O_k(|Ω|)` classical postprocessing satisfies, for every Lindbladian `L` and
every `L*_{Ω,τ} ∈ L_{k,ᾱ,Ω,τ}` attaining `opt_{Ω,τ}` with `τ + D_Ω ρ_Ω(L*_{Ω,τ}) ≤ ε_χ/2`, with
probability at least `1 − δ`, errors against `(h*_{Ω,τ}, G*_{Ω,τ})` at most
`ε_χ + C D_Ω (log(2 + ᾱ D_Ω/ε_χ))^C opt_{Ω,τ}`.
Reading: the printed `polylog(n/ε_χ)` and `polylog(D_Ω/ε_χ)` are read with `ᾱ` in the argument. -/
theorem proposition_6_1 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → εχ < 1 →
      0 < δ → δ < 1 →
      (∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 / εχ ^ 2 * (n : ℝ) ^ (2 * k - 2) * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / εχ)) ^ C ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * n / εχ)) ^ C ∧
        ∀ L : SOp n, IsLindbladian L → ∀ Ls : SOp n, InLk k abar Ls →
          (∀ L' : SOp n, InLk k abar L' → diamond (L - Ls) ≤ diamond (L - L')) →
          1 - δ ≤ succProb P L (fun o => CoeffClose k
            (εχ + C * (n : ℝ) ^ (k - 1) * (Real.log (2 + abar * n / εχ)) ^ C * diamond (L - Ls))
            o (coeffs Ls))) ∧
      ∀ (Ω : Finset (Pauli n × Pauli n)) (τ : ℝ), Ω ⊆ Iok n k → 0 < τ →
      ∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (DO k Ω : ℝ) ^ 2 / εχ ^ 2 * Real.log (2 * Ω.card / δ) *
          (Real.log (2 + abar * DO k Ω * Ω.card / εχ)) ^ C ∧
        (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = extract (candRec k Ω (yest ρ))) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k)
            (fun Lh => extract (candRec k Ω Lh)) (C * Ω.card)) ∧
        ∀ L : SOp n, IsLindbladian L → ∀ Ls : SOp n, InLkO k abar Ω τ Ls →
          (∀ L' : SOp n, InLkO k abar Ω τ L' → diamond (L - Ls) ≤ diamond (L - L')) →
          τ + (DO k Ω : ℝ) * rhoO k (chi Ls) Ω ≤ εχ / 2 →
          1 - δ ≤ succProb P L (fun o => CoeffClose k
            (εχ + C * DO k Ω * (Real.log (2 + abar * DO k Ω / εχ)) ^ C * diamond (L - Ls))
            o (coeffs Ls)) := by sorry

end RobustLindbladLearn
