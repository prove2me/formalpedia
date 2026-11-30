-- Prove2me | Theorems.hex_62.hex_f1.Thm_GlobalTheory_T_exists_pos_nat_smul_mem_of_fg_and_spanning_lattice
-- name    : GlobalTheory.T.exists_pos_nat_smul_mem_of_fg_and_spanning_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:23.709563+00:00
-- url     : https://prove2.me/theorems/62f1d63d-d115-42a5-a736-940a36b486e7
-- title:
--   T: exists pos nat smul mem of fg and spanning lattice
-- statement:
--   The T construction uses the exists pos nat smul mem of fg and spanning lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfFgAndSpanningLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosNatSmulMemOfFgAndSpanningLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLattice
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_8b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLatticeStatement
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

theorem GlobalTheory.T.exists_pos_nat_smul_mem_of_fg_and_spanning_lattice : ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)), Λ'.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → ∃ n : ℕ, 0 < n ∧ ∀ v ∈ Λ', (n : E) • v ∈ Λ := by sorry
