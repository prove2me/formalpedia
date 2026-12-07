-- Prove2me | Theorems.hex_68.hex_7f.Thm_GlobalTheory_T_valuation_eq_or_conj_of_under_maximalRealSubfield_eq
-- name    : GlobalTheory.T.valuation_eq_or_conj_of_under_maximalRealSubfield_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:55.332438+00:00
-- url     : https://prove2.me/theorems/687fcd58-7bd4-5545-954b-eb9cf6998e0c
-- title:
--   T: valuation eq or conj of under maximal Real Subfield eq
-- statement:
--   The T construction uses the valuation eq or conj of under maximal Real Subfield eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationEqOrConjOfUnderMaximalRealSubfieldEqStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationEqOrConjOfUnderMaximalRealSubfieldEqStatement.lean#L9-L10

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEqOrConjOfUnderMaximalRealSubfieldEq
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_e5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationEqOrConjOfUnderMaximalRealSubfieldEqStatement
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

theorem GlobalTheory.T.valuation_eq_or_conj_of_under_maximalRealSubfield_eq : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w u : Pl E), u.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) → (∀ y : E, w.valuation E y = u.valuation E y) ∨ (∀ y : E, w.valuation E y = u.valuation E (IsCMField.complexConj E y)) := by sorry
