-- Prove2me | Theorems.hex_d3.hex_9f.Thm_GlobalTheory_CuspRep_IsCuspForm_constantTerm_eq_zero
-- name    : GlobalTheory.CuspRep.IsCuspForm.constantTerm_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:18.480751+00:00
-- url     : https://prove2.me/theorems/d39fa7bb-1778-5e30-b15e-4e25d183ddf7
-- title:
--   Is Cusp Form: constant Term eq zero
-- statement:
--   The Is Cusp Form construction uses the constant Term eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZero.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermEqZero.lean#L16-L18

import Mathlib
import Definitions.hex_cb.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ArchimedeanCompact_AutomorphicFormsLeSm
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermEqZero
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

theorem GlobalTheory.CuspRep.IsCuspForm.constantTerm_eq_zero (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    (φ : Sm E a) (h : IsCuspForm φ) : AutomorphicForm.IsCuspidal (K := E) (n := a) φ.1 := by sorry
