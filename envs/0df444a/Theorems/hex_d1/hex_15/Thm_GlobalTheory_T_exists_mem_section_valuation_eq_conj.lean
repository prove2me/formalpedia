-- Prove2me | Theorems.hex_d1.hex_15.Thm_GlobalTheory_T_exists_mem_section_valuation_eq_conj
-- name    : GlobalTheory.T.exists_mem_section_valuation_eq_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:52:10.857646+00:00
-- url     : https://prove2.me/theorems/d1154b1b-5577-501d-a20e-72f5b965467c
-- title:
--   T: exists mem section valuation eq conj
-- statement:
--   The T construction uses the exists mem section valuation eq conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemSectionConjStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemSectionConjStatement.lean#L9-L10

import Mathlib
import Definitions.hex_84.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConj
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_53.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSectionConjStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mem_section_valuation_eq_conj : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (S : Set (Pl E)), IsSection S → ∀ u : Pl E, u ∉ S → ∃ w ∈ S, ∀ x : E, u.valuation E x = w.valuation E (IsCMField.complexConj E x) := by sorry
