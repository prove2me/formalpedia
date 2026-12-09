-- Prove2me | Theorems.hex_67.hex_50.Thm_DupuisDecoupling_Coding_lemma_2_10
-- name    : DupuisDecoupling.Coding.lemma_2_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:22.496706+00:00
-- url     : https://prove2.me/theorems/6750eb3b-fe74-5507-b5e4-68debc38ae8b
-- title:
--   Lemma 2.10: $\mathrm{Tr}_B[\psi^{AB}]=\mathrm{op}_{B\to A}(|\psi\rangle)\,\mathrm{op}_{B\to A}(|\psi\rangle)^\dagger$
-- statement:
--   For any $|\psi\rangle\in A\otimes B$,
--   $$\mathrm{Tr}_B[\psi^{AB}]=\mathrm{op}_{B\to A}(|\psi\rangle)\,\mathrm{op}_{B\to A}(|\psi\rangle)^\dagger,$$
--   where $\psi^{AB}=|\psi\rangle\langle\psi|$.
--
--   Differences from the source:
--   - encoding: op_{B→A}(|ψ⟩) for |ψ⟩ ∈ A ⊗ B → op (ψ ∘ Prod.swap); reason: op takes the first factor as input; swapping the factors gives op with input B
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.10, p. 30

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.10,
p. 30 (PDF 42).

"Lemma 2.10. Let |ψ⟩ ∈ A ⊗ B. Then, Tr_B[ψ^{AB}] = op_{B→A}(|ψ⟩) op_{B→A}(|ψ⟩)†."

`ψ^{AB} = |ψ⟩⟨ψ|`; `op_{B→A}(ψ) = op (ψ ∘ Prod.swap) : L(B, A)`.
-/

open Matrix

namespace DupuisDecoupling.Coding

/-- **Lemma 2.10.** `Tr_B |ψ⟩⟨ψ| = op_{B→A}(ψ) op_{B→A}(ψ)†`. -/
theorem lemma_2_10 {a b : Type} [Fintype b] (ψ : a × b → ℂ) :
    WildeQIT.partialTraceRight (ketbra ψ) = op (ψ ∘ Prod.swap) * (op (ψ ∘ Prod.swap))ᴴ := by sorry

end DupuisDecoupling.Coding
