-- Prove2me | Theorems.hex_d3.hex_63.Thm_HarrowThesis_UnitaryGates_lemma_2_2
-- name    : HarrowThesis.UnitaryGates.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:42.917544+00:00
-- url     : https://prove2.me/theorems/d3632ca0-6951-52f5-aa59-7f7590f44a75
-- title:
--   Lemma 2.2 (Submultiplicity of Schmidt number) — $\mathrm{Sch}(UV)\le\mathrm{Sch}(U)\mathrm{Sch}(V)$ and $\mathrm{Sch}(U|\psi\rangle)\le\mathrm{Sch}(U)\mathrm{Sch}(|\psi\rangle)$
-- statement:
--   For bipartite operators $U,V$ on $\mathcal H_A\otimes\mathcal H_B$ and a bipartite vector $|\psi\rangle$: (1) $\mathrm{Sch}(UV)\le\mathrm{Sch}(U)\,\mathrm{Sch}(V)$; (2) $\mathrm{Sch}(U|\psi\rangle)\le\mathrm{Sch}(U)\,\mathrm{Sch}(|\psi\rangle)$. Here $\mathrm{Sch}$ of an operator is the least number of terms $A_i\otimes B_i$ summing to it and $\mathrm{Sch}$ of a vector the least number of product vectors summing to it.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Sch(M) = number of terms of the operator-Schmidt decomposition (2.2); Sch(ψ) = number of Schmidt terms → least number of product terms (opSchmidtRank, schmidtNumber); reason: the book states "if M = A_1 ⊗ B_1 + … + A_m ⊗ B_m, then m ≥ Sch(M)" (p. 56) and Proposition 2.1's minimality clause, so the definitions agree
--   - generalization: |ψ⟩ a bipartite state (unit vector) → ψ any vector of ℂ^{A × B}; reason: the inequality holds verbatim for every vector; unit vectors give the printed statement
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 2.2, p. 56

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Lemma 2.2 (Submultiplicity of Schmidt number)**, Harrow, arXiv:quant-ph/0512255v1, p. 56.
For bipartite operators `U`, `V` on `H_A ⊗ H_B` and a bipartite vector `|ψ⟩`:
1. `Sch(UV) ≤ Sch(U) Sch(V)`;
2. `Sch(U|ψ⟩) ≤ Sch(U) Sch(|ψ⟩)`. -/
theorem lemma_2_2 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U V : Matrix (A × B) (A × B) ℂ) (ψ : A × B → ℂ) :
    opSchmidtRank (U * V) ≤ opSchmidtRank U * opSchmidtRank V ∧
    schmidtNumber (U *ᵥ ψ) ≤ opSchmidtRank U * schmidtNumber ψ := by sorry

end HarrowThesis.UnitaryGates
