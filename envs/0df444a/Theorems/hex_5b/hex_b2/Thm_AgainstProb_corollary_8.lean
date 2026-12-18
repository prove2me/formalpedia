-- Prove2me | Theorems.hex_5b.hex_b2.Thm_AgainstProb_corollary_8
-- name    : AgainstProb.corollary_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:47.326028+00:00
-- url     : https://prove2.me/theorems/5bb2279b-b8c3-5f15-9553-de105d64fad7
-- title:
--   Corollary 8 — an efficient representation is not robust
-- statement:
--   Let $H$ be a separable complex Hilbert space and $\mathcal M$ a set of measurements. If $P_{\mathcal M}$ is efficient, then $P_{\mathcal M}$ is not robust. Here efficient means: nested subspaces $V_1\subseteq V_2\subseteq\cdots$ with $\dim V_d=d$ and projections $\Pi_d$ onto them; $\mathcal M=\bigcup_{d\ge1}\mathcal M_d$ with $\mathcal M_d$ tomographically complete for states supported in $V_d$; for $d\le D$, $P_{\mathcal M_D|_{\Pi_d}}$ is decodable with $\varepsilon=0$ from the effects of $\mathcal M_d$; and the number of distinct effects of $\mathcal M_d$ is at most $Cd^k$, in the sense that at most $Cd^k$ positive operators suffice to write every effect $M(F)$ of a measurement in $\mathcal M_d$ as a finite nonnegative combination of them.
--
--   Differences from the source:
--   - reading: efficient (p. 7): M = ⋃_d M_d, tomographically complete M_d, consistency "using Definition 4 with ε = 0, P_{M_D|Π_d} is decodable from the effects of the measurements in M_d", polynomially many distinct effects in M_d → Efficient M: nested V_d with dim V_d = d, Π_d onto V_d, M = ⋃_{d≥1} M_d of POVMs on H, M_d tomographically complete on states supported in V_d, ExactlyDecodable (M_D|Π_d) (effects of M_d) for d ≤ D (one decoding operation per measurement, error 0 for every state), polynomial count as in the next line; reason: Definition 4 is the single-decoding-operation version of Definition B.2, and ε = 0 means exact decoding; nesting is read from "restricting from a D-dimensional to a d-dimensional Hilbert space"; elements of M are measurements on H as everywhere in the paper
--   - generalization: the number of distinct effects contained in M_d is at most polynomial in d → there are ∃ C k, ∀ d ≥ 1, a set G_d of at most C d^k positive operators such that every effect M(F) of a measurement in M_d is a finite nonnegative combination of elements of G_d; reason: for a finite-outcome POVM the distinct effects M({x}) form such a G_d, and taking G_d = all effects M(F) is also allowed, so the hypothesis is implied by either reading of "distinct effects" (counting only M({x}), or every M(F), which would make a d²-outcome POVM count 2^{d²} effects and exclude the SIC-POVMs of p. 8); the corollary only decodes from positive combinations, so G_d serves as the compressed list
--   - encoding: trace class, the trace norm ‖·‖₁ and the trace tr on a separable Hilbert space → published IsModulusTraceClass, modulusTraceNorm and basisOperatorTrace (scalar field ℂ, a chosen Hilbert basis); tr(·) is the real part of the basis trace; D(H) is the published HayashiHoeffding.IsDensityOp; reason: the basis trace and trace norm are basis independent on trace-class operators and the traces used are real; same instances
--   - encoding: a measurement is a POVM on a measurable space (Ω, Σ_M), continuous outcomes allowed → structure POVM with Ω : Type, M(F) = 0 off Σ_M, M(F) ≥ 0, M(Ω) = 1, and for every x the set function F ↦ ⟨x, M(F)x⟩ is a measure on Σ_M; reason: by polarization this is weak countable additivity; values off Σ_M are never used; every outcome space of the paper is a type of the first universe
--   - encoding: real suprema and infima (‖·‖_M, d_M, δ, distances to sets, ‖P_M(·)‖₁ as a supremum over finite measurable partitions) → ℝ≥0∞-valued suprema/infima; the total-variation norm as a supremum over finite disjoint measurable families; reason: the values are finite wherever the paper uses them; the supremum over disjoint families equals that over partitions; inf over ∅ is ⊤ (no junk 0)
-- source:
--   arXiv:2601.18872v2, Corollary 8, p. 7

import Mathlib
import Definitions.hex_0c.hex_98.Def_AgainstProb_Decoding

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace AgainstProb

/-- Corollary 8 (arXiv:2601.18872v2, p. 7): if the representation `P_M` is efficient, then `P_M`
is not robust. -/
theorem corollary_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (M : Set (POVM H)) (hM : Efficient M) :
    ¬ Robust M := by sorry

end AgainstProb
