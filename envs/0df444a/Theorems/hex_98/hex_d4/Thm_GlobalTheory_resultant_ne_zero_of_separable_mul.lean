-- Prove2me | Theorems.hex_98.hex_d4.Thm_GlobalTheory_resultant_ne_zero_of_separable_mul
-- name    : GlobalTheory.resultant_ne_zero_of_separable_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:13:57.296872+00:00
-- url     : https://prove2.me/theorems/98d4cf24-ac87-5d1b-acc6-a27330b8072e
-- title:
--   Global Theory: resultant ne zero of separable mul
-- statement:
--   The Global Theory construction uses the resultant ne zero of separable mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantNeZeroOfSeparableMul.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantNeZeroOfSeparableMul.lean#L9-L13

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantNeZeroOfSeparableMul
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

theorem GlobalTheory.resultant_ne_zero_of_separable_mul :
    ∀ (k : Type) [Field k] (P Q : k[X]), P.Monic → Q.Monic → (P * Q).Separable →
      resultant P Q ≠ 0 := by sorry
