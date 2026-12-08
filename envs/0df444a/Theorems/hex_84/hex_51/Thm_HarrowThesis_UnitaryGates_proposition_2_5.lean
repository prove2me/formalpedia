-- Prove2me | Theorems.hex_84.hex_51.Thm_HarrowThesis_UnitaryGates_proposition_2_5
-- name    : HarrowThesis.UnitaryGates.proposition_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:14.094481+00:00
-- url     : https://prove2.me/theorems/845186a9-356e-5518-9695-af1a0b5a47be
-- title:
--   Proposition 2.5 — a nonlocal unitary has positive classical capacity: $\langle U\rangle\ge C[c\to c]$ for some $C>0$
-- statement:
--   If the bipartite unitary $U$ on $\mathcal H_A\otimes\mathcal H_B$ is nonlocal, i.e. cannot be written as $U=U_A\otimes U_B$, then there is $C>0$ with $\langle U\rangle\ge C[c\to c]$ (Definition 1.16).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - generalization: U ∈ U_{d×d}, a gate on ℂ^d ⊗ ℂ^d ("the generalization to d_A × d_B is straightforward", p. 56) → a unitary on ℂ^A ⊗ ℂ^B for arbitrary finite nonempty A, B (d_A × d_B); reason: the book announces this generalization; A = B = Fin d gives the printed statement
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - encoding: nonlocal: "cannot be written as U = U_A ⊗ U_B" (p. 60), U_A, U_B local unitaries → no factorisation U = U_A ⊗ U_B with arbitrary matrices U_A, U_B; reason: if a unitary is a product of matrices, rescaling makes both factors unitary; same gates
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.5, p. 57

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.5**, Harrow, arXiv:quant-ph/0512255v1, p. 57 (proved p. 63). If the bipartite
unitary `U` is nonlocal (cannot be written as `U_A ⊗ U_B`), then `⟨U⟩ ≥ C[c → c]` for some
`C > 0`. -/
theorem proposition_2_5 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) (hnl : ¬ IsLocalGate U) :
    ∃ C : ℝ, 0 < C ∧ (gateRes U).Ge (C • cbit) := by sorry

end HarrowThesis.UnitaryGates
