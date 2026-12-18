-- Prove2me | Theorems.hex_65.hex_82.Thm_AgainstProb_theorem_6
-- name    : AgainstProb.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:29.41482+00:00
-- url     : https://prove2.me/theorems/65823a08-9274-5ff7-bc7d-a2f5cbc9b849
-- title:
--   Theorem 6 — asymptotic entropy at most 2^{δ_n 2^n} with δ_n → 0 implies non-robustness
-- statement:
--   Let $H$ be a separable complex Hilbert space and $\mathcal M$ a set of measurements on $H$ (any outcome spaces). If $P_{\mathcal M}$ has asymptotic entropy at most $(2^{\delta_n2^n})_{n\in\mathbb N}$ for a zero-sequence $(\delta_n)_{n\in\mathbb N}$, then $P_{\mathcal M}$ is not robust.
--
--   Differences from the source:
--   - generalization: M a tomographically complete set of measurements (Eq. (1), p. 1) → any set M of POVMs; reason: if P_M is not injective, pick ρ ≠ σ with d_M(ρ,σ) = 0; Σ = {σ}, ρ(n) = ρ violate Definition 1, so P_M is not robust; the statement specializes to the paper's for tomographically complete M
--   - encoding: nested projectors Π_{2^n} with rank(Π_{2^n}) ≥ 2^n → P n: orthogonal projections (IsStarProjection) with increasing ranges, finite rank and finrank ≥ 2^n; reason: notation (index 2^n written n); the restriction M|Π of p. 6 is defined for orthogonal finite-rank projectors
--   - encoding: |O| and H^{ε_n}(P_{M|Π}) ≤ H_n → Set.encard O ≤ H_n for some O of positive operators ε_n-decoding P_{M|Π_n}; reason: H^ε is the least such cardinality; encard counts infinite sets as ∞
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Theorem 6, p. 6

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Theorem 6 (arXiv:2601.18872v2, p. 6): if `P_M` has asymptotic entropy at most
`(2^{δ_n 2^n})_n` for a zero-sequence `(δ_n)_n`, then `P_M` is not robust. Stated for every set `M`
of POVMs (with arbitrary outcome spaces) on every separable Hilbert space `H`. -/
theorem theorem_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hM : AsymptoticEntropyAtMost M (fun n => (2 : ℝ) ^ (δ n * 2 ^ n))) :
    ¬ Robust M := by sorry

end AgainstProb
