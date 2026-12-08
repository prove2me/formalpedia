-- Prove2me | Theorems.hex_7e.hex_2e.Thm_HarrowThesis_UnitaryGates_theorem_2_9
-- name    : HarrowThesis.UnitaryGates.theorem_2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:23.3897+00:00
-- url     : https://prove2.me/theorems/7e2e5652-edcb-522a-9100-e513f0859c95
-- title:
--   Theorem 2.9 — the entanglement-assisted one-way classical capacity of a unitary is $C^E_\to(U)=\Delta\chi_U$
-- statement:
--   For a bipartite unitary $U$ on $\mathcal H_A\otimes\mathcal H_B$, $$C^E_\to(U)=\Delta\chi_U:=\sup_{\mathcal E}\big[I(X_A;B)_{U(\mathcal E)}-I(X_A;B)_{\mathcal E}\big]\qquad(2.20),$$ the supremum over all ensembles $\mathcal E=\sum_ip_i|i\rangle\langle i|^{X_A}\otimes|\psi_i\rangle\langle\psi_i|^{A_1A_2B_1B_2}$ of the form (2.14) — finitely many indices, $U$ acting on $A_1B_1=AB$, ancillas $A_2,B_2$ of any finite dimension, $B=B_1B_2$ — with $U(\mathcal E)=\sum_ip_i|i\rangle\langle i|\otimes(U^{A_1B_1}\otimes I)|\psi_i\rangle\langle\psi_i|(U^{A_1B_1}\otimes I)^\dagger$ (2.15). Mutual information in bits; both sides in the extended reals.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - generalization: U ∈ U_{d×d}, a gate on ℂ^d ⊗ ℂ^d ("the generalization to d_A × d_B is straightforward", p. 56) → a unitary on ℂ^A ⊗ ℂ^B for arbitrary finite nonempty A, B (d_A × d_B); reason: the book announces this generalization; A = B = Fin d gives the printed statement
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - reading: ∞[qq] (unlimited entanglement) in (C₁, 0, −∞) ∈ CCE(U) → ⟨U⟩ + R[qq] ≥ C[c → c] for some finite R > 0; reason: the thesis never defines ∞ as a rate; as in DHW05 and the uses on p. 20 ("[q → q] + ∞[qq] ≥ 2R[c → c]") and p. 74 ("max{C : ⟨U⟩ + ∞[qq] ≥ C[c → c]} =: C^E_→(U)"), it means entanglement is consumed at some finite rate
--   - reading: C^E_→(U) := max{C₁ : (C₁, 0, −∞) ∈ CCE(U)} and C^E_←(U) likewise (p. 61) → supremum in EReal of {0} ∪ {C > 0 : ∃ R > 0, ⟨U⟩ + R[qq] ≥ C[c → c]} (resp. [c ← c]); reason: the maximum exists (closedness, p. 61) and equals the supremum; C₁ = 0 is always achievable; EReal has no junk value
--   - encoding: ensembles (2.14): index register X_A, ancillas A_2, B_2 of any finite dimension; I(X_A; B)_E → index set Fin n, ancillas Fin kA, Fin kB for all n, kA, kB; I(X_A; B) computed on the cq state Σ_i p_i |i⟩⟨i| ⊗ Tr_{A_1A_2} ψ_i; supremum in EReal; reason: all systems are finite (§1.1.1); I(X_A; B) depends only on the X_A B marginal of E, which is that cq state; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 2.9, p. 64

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Theorem 2.9**, Harrow, arXiv:quant-ph/0512255v1, p. 64. For a bipartite unitary `U`,
`C^E_→(U) = ΔχU := sup_E [I(X_A; B)_{U(E)} − I(X_A; B)_E]` (2.20), where the supremum is over
all ensembles `E = Σ_i p_i |i⟩⟨i|^{X_A} ⊗ |ψ_i⟩⟨ψ_i|^{A₁A₂B₁B₂}` of the form (2.14) (`U` acting on
`A₁B₁`, ancillas `A₂`, `B₂` of any finite dimension, `B = B₁B₂`) and
`U(E) = Σ_i p_i |i⟩⟨i| ⊗ (U^{A₁B₁} ⊗ I)ψ_i(U^{A₁B₁} ⊗ I)†` (2.15). -/
theorem theorem_2_9 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    capEFwd U = deltaChi U := by sorry

end HarrowThesis.UnitaryGates
