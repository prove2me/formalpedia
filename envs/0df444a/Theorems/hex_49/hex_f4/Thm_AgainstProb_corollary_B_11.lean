-- Prove2me | Theorems.hex_49.hex_f4.Thm_AgainstProb_corollary_B_11
-- name    : AgainstProb.corollary_B_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:41.468037+00:00
-- url     : https://prove2.me/theorems/49f47ee0-b404-545c-ade0-ce08a0415daf
-- title:
--   Corollary B.11 — every representation has asymptotic entropy at most 2^{2^{n+log n+3}} (corrected: double exponent, printed single)
-- statement:
--   Let $H$ be a separable infinite-dimensional complex Hilbert space. For every set $\mathcal M$ of measurements, $P_{\mathcal M}$ has asymptotic entropy at most $(2^{2^{n+\log n+3}})_{n\in\mathbb N}$, $\log=\log_2$.
--
--   Differences from the source:
--   - correction: asymptotic entropy at most (2^{n+log(n)+3})_{n∈ℕ} (single exponent, PDF p. 29) → (2^{2^{n+log n+3}})_n (the double exponent of Lemma B.10); reason: typo: the corollary follows from Lemma B.10 on the same page, whose bound is 2^{2^{n+log(n)+3}}, and p. 6 says the asymptotic entropy of any representation is bounded by about (2^{2^n}); the printed form is false: with δ_n = (n + log n + 3)/2^n → 0 it would give M_all the hypothesis of Theorem 6, yet d_{M_all} = δ, so P_{M_all} is robust
--   - reading: a separable Hilbert space H → a separable H with ¬ FiniteDimensional ℂ H; reason: as in Lemma B.10: Definition 5 needs projectors of rank ≥ 2^n for every n
--   - encoding: log(n), including n = 0 → Real.logb 2 n, which is 0 at n = 0; reason: binary logarithm; the n = 0 term is immaterial for Definition 5
--   - encoding: nested projectors Π_{2^n} with rank(Π_{2^n}) ≥ 2^n → P n: orthogonal projections (IsStarProjection) with increasing ranges, finite rank and finrank ≥ 2^n; reason: notation (index 2^n written n); the restriction M|Π of p. 6 is defined for orthogonal finite-rank projectors
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Corollary B.11, p. 29

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Corollary B.11 (arXiv:2601.18872v2, p. 29), with the exponent of Lemma B.10: on an
infinite-dimensional separable `H`, the asymptotic entropy of any representation `P_M` is at most
`(2^{2^{n + log n + 3}})_n` (printed `(2^{n + log(n) + 3})_n`, a typo). -/
theorem corollary_B_11 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (M : Set (POVM H)) :
    AsymptoticEntropyAtMost M
      (fun n => (2 : ℝ) ^ ((2 : ℝ) ^ ((n : ℝ) + Real.logb 2 n + 3))) := by sorry

end AgainstProb
