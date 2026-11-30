-- Prove2me | Theorems.hex_db.hex_43.Thm_P2M_GlobalTheory_T_exists_algHom_algebraicClosure_apply_eq_pow__34caf71adf64
-- name    : P2M_GlobalTheory_T_exists_algHom_algebraicClosure_apply_eq_pow__34caf71adf64
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:21:30.93549+00:00
-- url     : https://prove2.me/theorems/db432cbb-3301-4823-a79a-c9c9f8028f26
-- title:
--   P2 M Global Theory T exists alg Hom algebraic Closure apply eq pow  34caf71adf64: P2 M Global Theory T exists alg Hom algebraic Closure apply eq pow  34caf71adf64
-- statement:
--   The P2 M Global Theory T exists alg Hom algebraic Closure apply eq pow  34caf71adf64 construction uses the P2 M Global Theory T exists alg Hom algebraic Closure apply eq pow  34caf71adf64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgHomAlgebraicClosureApplyEqPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgHomAlgebraicClosureApplyEqPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomAlgebraicClosureApplyEqPow
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_cb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgHomAlgebraicClosureApplyEqPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_algHom_algebraicClosure_apply_eq_pow__34caf71adf64 : ∀ (Ω : Type) [Field Ω] (K0 : Subfield Ω) (x : Ω), Transcendental K0 x → ∀ m : ℕ, 0 < m → ∃ τ : Ω →ₐ[K0] AlgebraicClosure Ω, τ x = algebraMap Ω (AlgebraicClosure Ω) x ^ m := by sorry

alias «GlobalTheory».«T».«exists_algHom_algebraicClosure_apply_eq_pow'» := P2M_GlobalTheory_T_exists_algHom_algebraicClosure_apply_eq_pow__34caf71adf64
