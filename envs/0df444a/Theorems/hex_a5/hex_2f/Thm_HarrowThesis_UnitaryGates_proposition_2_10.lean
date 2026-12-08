-- Prove2me | Theorems.hex_a5.hex_2f.Thm_HarrowThesis_UnitaryGates_proposition_2_10
-- name    : HarrowThesis.UnitaryGates.proposition_2_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:16.317732+00:00
-- url     : https://prove2.me/theorems/a52f5f97-a768-5066-a402-a336e8f731d5
-- title:
--   Proposition 2.10 — $E(U)\ge C_1+C_2+E$ for every $(C_1,C_2,E)\in CCE(U)$
-- statement:
--   For a bipartite unitary $U$, if $(C_1,C_2,E)\in CCE(U)$, i.e. $\langle U\rangle\ge C_1[c\to c]+C_2[c\leftarrow c]+E[qq]$ with negative rates denoting consumed resources, then $E(U)\ge C_1+C_2+E$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - generalization: U ∈ U_{d×d}, a gate on ℂ^d ⊗ ℂ^d ("the generalization to d_A × d_B is straightforward", p. 56) → a unitary on ℂ^A ⊗ ℂ^B for arbitrary finite nonempty A, B (d_A × d_B); reason: the book announces this generalization; A = B = Fin d gives the printed statement
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - reading: E(U) = "the largest E such that ⟨U⟩ ≥ E[qq]" (Eq. (2.6)) → supremum in EReal of {0} ∪ {E > 0 : ⟨U⟩ ≥ E[qq]}; reason: the maximum exists (the region is closed, p. 61) and equals the supremum; E = 0 (generate nothing) is always achievable and zα is defined for z > 0 only (Definition 1.20); EReal has no junk value on unbounded sets
--   - encoding: (C₁, C₂, E) ∈ CCE(U) with real rates, "when some of C₁, C₂ and E are negative, it means that the resource is being consumed" (p. 61) → InCCE: each negative rate z contributes (−z)[unit] to the left-hand side, each positive rate z[unit] to the right, zero rates nothing; reason: this is the book's convention, e.g. ⟨U⟩ + (−E)[qq] ≥ C₁[c → c] + C₂[c ← c] for E < 0
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.10, p. 65

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.10**, Harrow, arXiv:quant-ph/0512255v1, p. 65. For a bipartite unitary `U`, if
`(C₁, C₂, E) ∈ CCE(U)`, i.e. `⟨U⟩ ≥ C₁[c → c] + C₂[c ← c] + E[qq]` (negative rates consumed),
then `E(U) ≥ C₁ + C₂ + E`. -/
theorem proposition_2_10 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) (C₁ C₂ E : ℝ) (h : InCCE U C₁ C₂ E) :
    ((C₁ + C₂ + E : ℝ) : EReal) ≤ entCap U := by sorry

end HarrowThesis.UnitaryGates
