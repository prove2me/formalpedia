-- Prove2me | Theorems.hex_b6.hex_17.Thm_P2M_GlobalTheory_T_finprod_eq_finprod_mem_fibres_of_section__dc0c8fe2e9ef
-- name    : P2M_GlobalTheory_T_finprod_eq_finprod_mem_fibres_of_section__dc0c8fe2e9ef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:24.128661+00:00
-- url     : https://prove2.me/theorems/b617005b-bb40-5f83-b060-56f39a7f159e
-- title:
--   P2 M Global Theory T finprod eq finprod mem fibres of section  dc0c8fe2e9ef: P2 M Global Theory T finprod eq finprod mem fibres of section  dc0c8fe2e9ef
-- statement:
--   The P2 M Global Theory T finprod eq finprod mem fibres of section  dc0c8fe2e9ef construction uses the P2 M Global Theory T finprod eq finprod mem fibres of section  dc0c8fe2e9ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinprodEqFinprodMemFibresOfSectionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinprodEqFinprodMemFibresOfSectionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSection
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSectionStatement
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

theorem P2M_GlobalTheory_T_finprod_eq_finprod_mem_fibres_of_section__dc0c8fe2e9ef : ∀ {α γ M : Type} [CommMonoid M] (p : α → γ) (S : Set α) (f : α → M), (∀ x, ∃! s, s ∈ S ∧ p s = p x) → (Function.mulSupport f).Finite → ∏ᶠ x, f x = ∏ᶠ s ∈ S, ∏ᶠ x ∈ {x | p x = p s}, f x := by sorry

alias «GlobalTheory».«T».«finprod_eq_finprod_mem_fibres_of_section'» := P2M_GlobalTheory_T_finprod_eq_finprod_mem_fibres_of_section__dc0c8fe2e9ef
