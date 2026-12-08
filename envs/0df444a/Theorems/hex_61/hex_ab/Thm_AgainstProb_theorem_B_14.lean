-- Prove2me | Theorems.hex_61.hex_ab.Thm_AgainstProb_theorem_B_14
-- name    : AgainstProb.theorem_B_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:34.582977+00:00
-- url     : https://prove2.me/theorems/61ab2ee5-8a1b-5f82-bfb8-e09555c53280
-- title:
--   Theorem B.14 — asymptotic size at most 2^{ε_n 2^{2n}} with ε_n → 0 implies non-robustness
-- statement:
--   Let $H$ be a separable complex Hilbert space and $\mathcal M$ a set of measurements on $H$. If there is a zero-sequence $(\varepsilon_n)_{n\in\mathbb N}$ such that $\mathcal M$ has asymptotic size at most $(2^{\varepsilon_n2^{2n}})_{n\in\mathbb N}$, then $P_{\mathcal M}$ is not robust.
--
--   Differences from the source:
--   - generalization: M a tomographically complete set of measurements (Eq. (1), p. 1) → any set M of POVMs; reason: if P_M is not injective, pick ρ ≠ σ with d_M(ρ,σ) = 0; Σ = {σ}, ρ(n) = ρ violate Definition 1, so P_M is not robust; the statement specializes to the paper's for tomographically complete M
--   - reading: Definition B.13: "a nested family of projectors with rank(Π_{2^n}) ≥ 2^n" → orthogonal projections of finite rank ≥ 2^n with increasing ranges; reason: Definition B.13 repeats Definition 5, whose projectors are the orthogonal finite-rank projectors Π of the restriction M|Π (p. 6), and the proof works in the finite dimension of Π_{2^n}
--   - encoding: |M|_{Π_{2^n}}|, the number of restricted measurements → Set.encard of {M|Π_n : M ∈ M}; two restricted measurements are equal when outcome space and effects agree; reason: the size of the set of restrictions; encard counts infinite sets as ∞
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Theorem B.14, p. 30

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Theorem B.14 (arXiv:2601.18872v2, p. 30): if there is a zero-sequence `(ε_n)_n` such that `M`
has asymptotic size at most `(2^{ε_n 2^{2n}})_n`, then `P_M` is not robust. -/
theorem theorem_B_14 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hM : AsymptoticSizeAtMost M (fun n => (2 : ℝ) ^ (ε n * 2 ^ (2 * n)))) :
    ¬ Robust M := by sorry

end AgainstProb
