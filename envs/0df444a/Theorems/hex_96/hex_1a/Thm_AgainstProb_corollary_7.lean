-- Prove2me | Theorems.hex_96.hex_1a.Thm_AgainstProb_corollary_7
-- name    : AgainstProb.corollary_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:31.001732+00:00
-- url     : https://prove2.me/theorems/961a2c67-3aa5-51d6-8af3-8fe0e6f93416
-- title:
--   Corollary 7 — the representation by local (product) measurements on H_A ⊗ H_B is not robust
-- statement:
--   Let $H_A,H_B$ be separable infinite-dimensional Hilbert spaces and $\mathcal M_\otimes$ the set of local measurements $M_A\otimes M_B$ on $H_A\otimes H_B$. The representation $P_{\mathcal M_\otimes}$ is not robust.
--
--   Differences from the source:
--   - encoding: separable infinite-dimensional H_A, H_B and the Hilbert tensor product H_A ⊗ H_B → H_A = H_B = ℓ²(ℕ), H_A ⊗ H_B = ℓ²(ℕ × ℕ) with e_i ⊗ e_j ↦ e_(i,j); A ⊗ B characterized by its matrix elements; reason: every such H_X is unitarily equivalent to ℓ²(ℕ) and robustness, fragility and d_M are invariant under unitary equivalence
--   - encoding: M⊗ = {M_A ⊗ M_B}, the product POVM on (Ω_A × Ω_B, Σ_A ⊗ Σ_B) with (M_A ⊗ M_B)(F_A × F_B) = M_A(F_A) ⊗ M_B(F_B) → POVMs N with a measurable bijection φ : Ω_N ≃ Ω_A × Ω_B such that N(φ⁻¹(F_A × F_B)) = M_A(F_A) ⊗ M_B(F_B) on rectangles (prodPOVMs); reason: rectangles determine the product POVM; relabelling outcomes by a measurable bijection leaves ‖P_M(·)‖₁ and d_M unchanged
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Corollary 7, p. 7

import Mathlib
import Definitions.hex_14.hex_93.Def_AgainstProb_Bipartite

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Corollary 7 (arXiv:2601.18872v2, p. 7): the representation `P_{M⊗}` by local (product)
measurements on `H_A ⊗ H_B` is not robust (`H_A = H_B = ℓ²(ℕ)`, `H_A ⊗ H_B = ℓ²(ℕ × ℕ)`). -/
theorem corollary_7 : ¬ Robust prodPOVMs := by sorry

end AgainstProb
