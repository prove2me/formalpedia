-- Prove2me | Theorems.hex_d4.hex_9c.Thm_GlobalTheory_UnitaryClasses_gramOn_one_det_totallyPositive
-- name    : GlobalTheory.UnitaryClasses.gramOn_one_det_totallyPositive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:36.855179+00:00
-- url     : https://prove2.me/theorems/d49c3a08-ccf1-5b14-80a8-d9276cd20979
-- title:
--   Unitary Classes: gram On one det totally Positive
-- statement:
--   The Unitary Classes construction uses the gram On one det totally Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetHermitianTotallyPositive.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetHermitianTotallyPositive.lean#L33-L51

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_66.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveMulVecMapBasis
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetHermitianTotallyPositive
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses

theorem GlobalTheory.UnitaryClasses.gramOn_one_det_totallyPositive : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (V : Submodule E (Fin n → E)), (gramOn (IsCMField.complexConj E).toRingEquiv.toRingHom 1 V).det ≠ 0 ∧ ∀ τ : E →+* ℂ, ∃ r : ℝ, 0 < r ∧ τ (gramOn (IsCMField.complexConj E).toRingEquiv.toRingHom 1 V).det = r := by sorry
