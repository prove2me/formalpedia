-- Prove2me | Theorems.hex_9f.hex_ee.Thm_RobustLindbladLearn_corollary_6_2
-- name    : RobustLindbladLearn.corollary_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:55.032309+00:00
-- url     : https://prove2.me/theorems/9feef5af-a9a1-5d27-8223-65b35787b0a4
-- title:
--   Corollary 6.2 — local misspecification under Lieb–Robinson truncation: Proposition 6.1 relative to the minimizers of Φ_{d′}
-- statement:
--   Corollary 6.2 (Local misspecification under Lieb–Robinson truncation), arXiv:2606.23652v2, p. 39. Fix k ≥ 1, r₀, d' ∈ ℕ₀. There is C such that for every n ≥ 1, supplied ᾱ > 0 and ε_χ, δ ∈ (0, 1), the protocols of Proposition 6.1 (same resources) satisfy, for every finite metric on [n], every function ε_LR satisfying the uniform truncation estimate (52) over L^geo_{k,ᾱ,r₀} and every bound Δ^{d'}_LR on its uniform tail (54), with η_{d'}(Δ) = sup_{P ∈ P_{n,≤k}} sup_{‖X‖_∞ ≤ 1, supp X ⊆ B_{d'r₀}(supp P)} ‖Δ†(X)‖_∞ and Φ_{d'}(L') = η_{d'}(L − L') + Δ^{d'}_LR ‖(L − L')†‖_{∞→∞}: (generic) for every Lindbladian L and every minimizer L^{*,d'}_loc of Φ_{d'} over L^geo_{k,ᾱ,r₀}, with probability at least 1 − δ, the coefficient errors against L^{*,d'}_loc are at most ε_χ + C n^{k−1} (log(2 + ᾱn/ε_χ))^C opt^{d'}_loc, opt^{d'}_loc = Φ_{d'}(L^{*,d'}_loc); (supplied candidate) for every supplied Ω, τ > 0, every Lindbladian L and every minimizer L^{*,d'}_{loc,Ω,τ} of Φ_{d'} over L^geo_{k,ᾱ,r₀} ∩ L_{k,ᾱ,Ω,τ} with τ + D_Ω ρ_Ω(L^{*,d'}_{loc,Ω,τ}) ≤ ε_χ/2, with probability at least 1 − δ, the errors are at most ε_χ + C D_Ω (log(2 + ᾱ D_Ω/ε_χ))^C opt^{d'}_{loc,Ω,τ}.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - encoding: any Lindbladian generator L → IsLindbladian L: e^{tL} completely positive (published IsCP) and trace preserving for all t ≥ 0; reason: a GKSL generator is the generator of a CPTP semigroup; same instances
--   - encoding: a best-fitting generator attaining the infimum (opt, opt_{Ω,τ}, opt^{d'}_loc) → an arbitrary minimizer L* of the class (hypothesis: its value is ≤ that of every member), with opt its value; reason: the paper asserts attainment and states the bounds for such a minimizer; same instances
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: polylog factors in B/γ and n (resp. polylog(n/ε_χ), polylog(D_Ω/ε_χ)) → polylog argument including ᾱ; reason: the proof's interpolation degree depends on log ᾱ and the paper assumes ᾱ = O(1) (p. 3) (S10)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω|) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: Δ^{d′}_LR := sup_{P,u} ε_LR(d′r₀, u, supp P) → any bound Δ with ε_LR(d′r₀, u, supp P) ≤ Δ for all P ∈ P_{n,≤k}, 0 ≤ u ≤ T; reason: the least such bound is the paper's Δ^{d′}_LR; a larger Δ only weakens the conclusion; avoids a junk supremum
--   - generalization: a finite metric space of effective dimension D (constants C_vol, C_∂) → any finite metric on [n]; reason: the volume-growth constants enter only (53), not the corollary; specializes to the source
--   - generalization: the protocols of Proposition 6.1 for the fixed geometry → the same protocol for every metric, ε_LR and Δ (chosen before the geometry); reason: the proof reuses Proposition 6.1's protocol unchanged; specializes to the source
--   - encoding: L^geo_{k,ᾱ,r₀} with fixed decompositions, L′_B = Σ_{Z⊆B} L′_Z, (52) → InLgeo, restrictD, LRTrunc (uniform over every geometric witness decomposition); reason: same objects
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 6.2, p. 39

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 6.2 (Local misspecification under Lieb–Robinson truncation), arXiv:2606.23652v2,
p. 39. Fix `k ≥ 1`, `r₀, d' ∈ ℕ₀`. There is `C` such that for every `n ≥ 1`, supplied `ᾱ > 0` and
`ε_χ, δ ∈ (0, 1)`, the protocols of Proposition 6.1 (same resources) satisfy, for every finite
metric on `[n]`, every function `ε_LR` satisfying the uniform truncation estimate (52) over
`L^geo_{k,ᾱ,r₀}` and every bound `Δ^{d'}_LR` on its uniform tail (54), with
`η_{d'}(Δ) = sup_{P ∈ P_{n,≤k}} sup_{‖X‖_∞ ≤ 1, supp X ⊆ B_{d'r₀}(supp P)} ‖Δ†(X)‖_∞` and
`Φ_{d'}(L') = η_{d'}(L − L') + Δ^{d'}_LR ‖(L − L')†‖_{∞→∞}`:
(generic) for every Lindbladian `L` and every minimizer `L^{*,d'}_loc` of `Φ_{d'}` over
`L^geo_{k,ᾱ,r₀}`, with probability at least `1 − δ`, the coefficient errors against
`L^{*,d'}_loc` are at most `ε_χ + C n^{k−1} (log(2 + ᾱn/ε_χ))^C opt^{d'}_loc`,
`opt^{d'}_loc = Φ_{d'}(L^{*,d'}_loc)`;
(supplied candidate) for every supplied `Ω`, `τ > 0`, every Lindbladian `L` and every minimizer
`L^{*,d'}_{loc,Ω,τ}` of `Φ_{d'}` over `L^geo_{k,ᾱ,r₀} ∩ L_{k,ᾱ,Ω,τ}` with
`τ + D_Ω ρ_Ω(L^{*,d'}_{loc,Ω,τ}) ≤ ε_χ/2`, with probability at least `1 − δ`, the errors are at most
`ε_χ + C D_Ω (log(2 + ᾱ D_Ω/ε_χ))^C opt^{d'}_{loc,Ω,τ}`. -/
theorem corollary_6_2 (k : ℕ) (hk : 1 ≤ k) (r0 d' : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → εχ < 1 →
      0 < δ → δ < 1 →
      (∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 / εχ ^ 2 * (n : ℝ) ^ (2 * k - 2) * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / εχ)) ^ C ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * n / εχ)) ^ C ∧
        ∀ (μ : SiteMetric n) (εLR : ℝ → ℝ → Finset (Fin n) → ℝ) (ΔLR : ℝ),
          LRTrunc μ k abar r0 εLR → TailBound k abar r0 d' εLR ΔLR →
          ∀ L : SOp n, IsLindbladian L → ∀ Ls : SOp n, InLgeo μ k abar r0 Ls →
            (∀ L' : SOp n, InLgeo μ k abar r0 L' →
              PhiLoc μ k r0 d' ΔLR L Ls ≤ PhiLoc μ k r0 d' ΔLR L L') →
            1 - δ ≤ succProb P L (fun o => CoeffClose k
              (εχ + C * (n : ℝ) ^ (k - 1) * (Real.log (2 + abar * n / εχ)) ^ C *
                PhiLoc μ k r0 d' ΔLR L Ls) o (coeffs Ls))) ∧
      ∀ (Ω : Finset (Pauli n × Pauli n)) (τ : ℝ), Ω ⊆ Iok n k → 0 < τ →
      ∃ P : Protocol n (CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (DO k Ω : ℝ) ^ 2 / εχ ^ 2 * Real.log (2 * Ω.card / δ) *
          (Real.log (2 + abar * DO k Ω * Ω.card / εχ)) ^ C ∧
        (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = extract (candRec k Ω (yest ρ))) ∧
          SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k)
            (fun Lh => extract (candRec k Ω Lh)) (C * Ω.card)) ∧
        ∀ (μ : SiteMetric n) (εLR : ℝ → ℝ → Finset (Fin n) → ℝ) (ΔLR : ℝ),
          LRTrunc μ k abar r0 εLR → TailBound k abar r0 d' εLR ΔLR →
          ∀ L : SOp n, IsLindbladian L → ∀ Ls : SOp n,
            InLgeo μ k abar r0 Ls → InLkO k abar Ω τ Ls →
            (∀ L' : SOp n, InLgeo μ k abar r0 L' → InLkO k abar Ω τ L' →
              PhiLoc μ k r0 d' ΔLR L Ls ≤ PhiLoc μ k r0 d' ΔLR L L') →
            τ + (DO k Ω : ℝ) * rhoO k (chi Ls) Ω ≤ εχ / 2 →
            1 - δ ≤ succProb P L (fun o => CoeffClose k
              (εχ + C * DO k Ω * (Real.log (2 + abar * DO k Ω / εχ)) ^ C *
                PhiLoc μ k r0 d' ΔLR L Ls) o (coeffs Ls)) := by sorry

end RobustLindbladLearn
