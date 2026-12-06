-- Prove2me | Theorems.hex_b1.hex_a0.Thm_GlobalTheory_CuspRep_IsCuspForm_mem_cuspForms
-- name    : GlobalTheory.CuspRep.IsCuspForm.mem_cuspForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:59.133598+00:00
-- url     : https://prove2.me/theorems/b1a09c94-8670-514f-b3d0-23e569ac322c
-- title:
--   Is Cusp Form: mem cusp Forms
-- statement:
--   The Is Cusp Form construction uses the mem cusp Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZero.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZero.lean#L13-L14

import Mathlib
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
import Theorems.hex_1a.hex_1a.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_cuspForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.IsCuspForm.mem_cuspForms {φ : Sm E a} (h : IsCuspForm φ) : φ.1 ∈ cuspForms E a := by sorry
