-- Prove2me | Theorems.hex_ce.hex_de.Thm_GlobalTheory_T_exists_finite_relIndex_stabilizer_commensurable_lattice
-- name    : GlobalTheory.T.exists_finite_relIndex_stabilizer_commensurable_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:26:07.397835+00:00
-- url     : https://prove2.me/theorems/cedef129-5f2f-4fc6-88be-a08f889b67c4
-- title:
--   T: exists finite rel Index stabilizer commensurable lattice
-- statement:
--   The T construction uses the exists finite rel Index stabilizer commensurable lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteRelIndexStabilizerCommensurableLattiStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteRelIndexStabilizerCommensurableLattiStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRelIndexStabilizerCommensurableLatti
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_34.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteRelIndexStabilizerCommensurableLattiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_relIndex_stabilizer_commensurable_lattice : ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)) (n : ℕ), 0 < n → Λ.FG → (∀ v ∈ Λ', (n : E) • v ∈ Λ) → (∀ v ∈ Λ, (n : E) • v ∈ Λ') → ∀ G : Subgroup (GL (Fin r) E), (∀ γ ∈ G, ∀ x, x ∈ Λ ↔ (γ : Matrix (Fin r) (Fin r) E).mulVec x ∈ Λ) → ∃ K : Subgroup (GL (Fin r) E), K.relIndex G ≠ 0 ∧ ∀ γ ∈ K, ∀ x, x ∈ Λ' ↔ (γ : Matrix (Fin r) (Fin r) E).mulVec x ∈ Λ' := by sorry
