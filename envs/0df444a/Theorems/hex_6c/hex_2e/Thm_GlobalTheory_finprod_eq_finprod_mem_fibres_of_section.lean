-- Prove2me | Theorems.hex_6c.hex_2e.Thm_GlobalTheory_finprod_eq_finprod_mem_fibres_of_section
-- name    : GlobalTheory.finprod_eq_finprod_mem_fibres_of_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:11:40.822613+00:00
-- url     : https://prove2.me/theorems/6c2e5296-df8d-538f-9dfc-83320632ac82
-- title:
--   Global Theory: finprod eq finprod mem fibres of section
-- statement:
--   The Global Theory construction uses the finprod eq finprod mem fibres of section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinprodEqFinprodMemFibresOfSection.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinprodEqFinprodMemFibresOfSection.lean#L8-L43

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_c3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSection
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
open GlobalTheory

theorem GlobalTheory.finprod_eq_finprod_mem_fibres_of_section :
    ∀ {α γ M : Type} [CommMonoid M] (p : α → γ) (S : Set α) (f : α → M),
      (∀ x, ∃! s, s ∈ S ∧ p s = p x) → (Function.mulSupport f).Finite →
        ∏ᶠ x, f x = ∏ᶠ s ∈ S, ∏ᶠ x ∈ {x | p x = p s}, f x := by sorry
