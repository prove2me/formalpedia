-- Prove2me | Theorems.hex_85.hex_25.Thm_GlobalTheory_T_exists_conj_mem_closure_of_isCompact
-- name    : GlobalTheory.T.exists_conj_mem_closure_of_isCompact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:23:11.717935+00:00
-- url     : https://prove2.me/theorems/8525c686-1fad-53c0-b859-c9d803610d76
-- title:
--   T: exists conj mem closure of is Compact
-- statement:
--   The T construction uses the exists conj mem closure of is Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseConjMemClosureOfIsCompactStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseConjMemClosureOfIsCompactStatement.lean#L10-L11

import Mathlib
import Definitions.hex_8e.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseConjMemClosureOfIsCompact
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_6d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseConjMemClosureOfIsCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_conj_mem_closure_of_isCompact : ∀ (X : Type) [Monoid X] [TopologicalSpace X] [ContinuousMul X] [T2Space X] (H C : Set X), IsCompact C → ∀ g : X, (∀ W ∈ 𝓝 g, ∃ c ∈ C, ∃ c' ∈ C, c * c' = 1 ∧ c' * c = 1 ∧ ∃ w ∈ W, c * w * c' ∈ H) → ∃ c ∈ C, ∃ c' ∈ C, c * c' = 1 ∧ c' * c = 1 ∧ c * g * c' ∈ closure H := by sorry
