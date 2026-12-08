-- Prove2me | Theorems.hex_d0.hex_4b.Thm_RobustLindbladLearn_corollary_3_10
-- name    : RobustLindbladLearn.corollary_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:40.714709+00:00
-- url     : https://prove2.me/theorems/d04b3d00-ae50-5e36-9630-7b7cb00ea2c3
-- title:
--   Corollary 3.10 — threshold structure learning with B ≥ D₋, Bρ₊ ≤ γ/2: Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ} from Õ_k(ᾱ²B²γ^{−2}log(n/δ)) samples
-- statement:
--   Corollary 3.10 (Threshold structure learning), arXiv:2606.23652v2, pp. 22–23. Fix k ≥ 1, a decision threshold λ > 0 and a margin 0 < γ < λ; D₋ = D_{λ−γ}, ρ₊ = ρ_{λ+γ}. (deterministic) If the supplied bound satisfies B ≥ D₋ and B ρ₊ ≤ γ/2, and the PTM estimates have accuracy ε_L ≤ γ/(2B), then Algorithm 2 run with threshold λ outputs Ω̂_λ ⊆ I°_k with |χ_{P,Q}| > λ + γ ⟹ (P,Q) ∈ Ω̂_λ and |χ_{P,Q}| ≤ λ − γ ⟹ (P,Q) ∉ Ω̂_λ, with O_k(n^k) classical postprocessing (a straight-line program of at most C n^k operations). (sampling) With the process-shadow derivative routine, there is C such that for every n ≥ 1, ᾱ > 0, B ≥ 1 and δ ∈ (0, 1) a protocol with N ≤ C ᾱ² B² γ^{−2} log(2n/δ) (log(2 + ᾱBn/γ))^C samples (polylog factors in B/γ and n; ᾱ added to the polylog argument, declared reading) and times in [0, (4ᾱk)^{−1}] outputs, for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ, D₋ ≤ B and Bρ₊ ≤ γ/2, with probability at least 1 − δ a set Ω̂_λ with Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}. (The exact-threshold case ρ₊ = 0 and constant B are instances.)
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: polylog factors in B/γ and n (resp. polylog(n/ε_χ), polylog(D_Ω/ε_χ)) → polylog argument including ᾱ; reason: the proof's interpolation degree depends on log ᾱ and the paper assumes ᾱ = O(1) (p. 3) (S10)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: "In the exact threshold case ρ₊ = 0…", "If a constant certified bound B is supplied…" → not separate clauses; reason: instances of the stated bound
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.10, pp. 22–23

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.10 (Threshold structure learning), arXiv:2606.23652v2, pp. 22–23. Fix `k ≥ 1`,
a decision threshold `λ > 0` and a margin `0 < γ < λ`; `D₋ = D_{λ−γ}`, `ρ₊ = ρ_{λ+γ}`.
(deterministic) If the supplied bound satisfies `B ≥ D₋` and `B ρ₊ ≤ γ/2`, and the PTM estimates
have accuracy `ε_L ≤ γ/(2B)`, then Algorithm 2 run with threshold `λ` outputs `Ω̂_λ ⊆ I°_k` with
`|χ_{P,Q}| > λ + γ ⟹ (P,Q) ∈ Ω̂_λ` and `|χ_{P,Q}| ≤ λ − γ ⟹ (P,Q) ∉ Ω̂_λ`, with `O_k(n^k)`
classical postprocessing (a straight-line program of at most `C n^k` operations).
(sampling) With the process-shadow derivative routine, there is `C` such that for every `n ≥ 1`,
`ᾱ > 0`, `B ≥ 1` and `δ ∈ (0, 1)` a protocol with
`N ≤ C ᾱ² B² γ^{−2} log(2n/δ) (log(2 + ᾱBn/γ))^C` samples (polylog factors in `B/γ` and `n`;
`ᾱ` added to the polylog argument, declared reading) and times in `[0, (4ᾱk)^{−1}]` outputs, for
every generator with a local-positive `k`-local decomposition of weighted strength at most `ᾱ`,
`D₋ ≤ B` and `Bρ₊ ≤ γ/2`, with probability at least `1 − δ` a set `Ω̂_λ` with
`Ω_{λ+γ} ⊆ Ω̂_λ ⊆ Ω_{λ−γ}`. (The exact-threshold case `ρ₊ = 0` and constant `B` are instances.) -/
theorem corollary_3_10 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (D : Decomp n) (lam γ B εL : ℝ) (Lh : Arr n), 0 < γ → γ < lam →
      (DO k (OmegaT k (chi (genK k D)) (lam - γ)) : ℝ) ≤ B →
      B * rhoO k (chi (genK k D)) (OmegaT k (chi (genK k D)) (lam + γ)) ≤ γ / 2 →
      εL ≤ γ / (2 * B) → PTMAcc k εL (genK k D) Lh →
      alg2Set k lam Lh ⊆ Iok n k ∧
      (∀ v ∈ Iok n k, lam + γ < ‖chi (genK k D) v.1 v.2‖ → v ∈ alg2Set k lam Lh) ∧
      (∀ v ∈ Iok n k, ‖chi (genK k D) v.1 v.2‖ ≤ lam - γ → v ∉ alg2Set k lam Lh)) ∧
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (lam : ℝ), 0 < lam →
        SLPComputes (fun _ : Arr n => True) (encPTM k) (decSetArr k) (SetArrAgree k)
          (fun Lh => (alg2Set k lam Lh, alg2Est k lam Lh)) (C * (n : ℝ) ^ k)) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ abar lam γ B δ : ℝ, 0 < abar → 0 < γ → γ < lam → 1 ≤ B →
        0 < δ → δ < 1 →
        ∃ P : Protocol n (Finset (Pauli n × Pauli n)),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * B ^ 2 / γ ^ 2 * Real.log (2 * n / δ) *
            (Real.log (2 + abar * B * n / γ)) ^ C ∧
          (∃ yest : P.Record → Arr n, ∀ ρ, P.output ρ = alg2Set k lam (yest ρ)) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar →
            (DO k (OmegaT k (chi (genK k D)) (lam - γ)) : ℝ) ≤ B →
            B * rhoO k (chi (genK k D)) (OmegaT k (chi (genK k D)) (lam + γ)) ≤ γ / 2 →
            1 - δ ≤ succProb P (genK k D) (fun o => OmegaT k (chi (genK k D)) (lam + γ) ⊆ o ∧
              o ⊆ OmegaT k (chi (genK k D)) (lam - γ)) := by sorry

end RobustLindbladLearn
