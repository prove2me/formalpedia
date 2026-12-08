-- Prove2me | Theorems.hex_a6.hex_b1.Thm_OneShotDecoupling_theorem_5_2
-- name    : OneShotDecoupling.theorem_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:03.097884+00:00
-- url     : https://prove2.me/theorems/a6b14c31-d5cb-5cc9-9d98-d2001bb9fc79
-- title:
--   Theorem 5.2 (Achievability for Quantum State Merging) — $l^\varepsilon\le H^{\varepsilon^2/13}_{\max}(A|B)_\rho+4\log\frac1\varepsilon+2\log13$
-- statement:
--   The minimal entanglement cost for quantum state merging of $\rho_{AB}\in\mathcal S_=(\mathcal H_{AB})$ with error $\varepsilon>0$ is upper bounded by $l^\varepsilon\le H^{\varepsilon^2/13}_{\max}(A|B)_\rho+4\log(1/\varepsilon)+2\log13$ (85). This holds for every purification $\rho_{ABE}$ of $\rho_{AB}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - reading: "the minimal entanglement cost for quantum state merging of ρ_AB with error ε" (Definition 5.1, footnote 6) → minMergingCost ψ ε: the infimum in EReal of log K − log L over K, L ≥ 1 and all merging protocols; reason: footnote 6: K, L ∈ N, so the minimum need not be attained; the infimum is the quantity bounded, and it is −∞ when costs are unbounded below (ε ≥ 1)
--   - reading: "a purification ρ_ABE of ρ_AB" → stated for every purification |ψ⟩ of ρ_AB on every finite reference system E; reason: Definition 5.1 says a purification; purifications differ by an isometry on E, which commutes with E ⊗ id_E and preserves the purified distance, so the cost does not depend on the choice
--   - encoding: systems A_0, B_0, A_1, B_1 with maximally entangled Φ^K, Φ^L of Schmidt rank K, L; B' a copy of A → A_0 = B_0 = C^K, A_1 = B_1 = C^L with the standard maximally entangled states, B' = C^A; reason: local isometric embeddings and compressions to the Schmidt supports are one-way LOCC and preserve the purified distance, so the set of achievable costs is unchanged
--   - encoding: local operation and classical forward communication process → E = Σ_x 𝒜_x ⊗ ℬ_x over finitely many outcomes x, {𝒜_x} CP maps whose sum is a TPCPM and every ℬ_x a TPCPM; reason: this is the definition of a one-way LOCC map in finite dimensions
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Theorem 5.2, p. 21

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_c6.hex_f9.Def_OneShotDecoupling_Merging

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Theorem 5.2** (Achievability for Quantum State Merging), p. 21, (85). The minimal
entanglement cost for quantum state merging of `ρ_AB ∈ S_=(H_AB)` with error `ε > 0` satisfies
`l^ε ≤ H^{ε²/13}_max(A|B)_ρ + 4 log(1/ε) + 2 log 13` (for any purification `ρ_ABE = |ψ⟩⟨ψ|`). -/
theorem theorem_5_2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (ψ : (A × B) × E → ℂ) (hψ : IsPurification ψ ρ) (ε : ℝ) (hε : 0 < ε) :
    minMergingCost ψ ε ≤
      smoothHmax (ε ^ 2 / 13) ρ + ((4 * Real.logb 2 (1 / ε) + 2 * Real.logb 2 13 : ℝ) : EReal) := by sorry

end OneShotDecoupling
