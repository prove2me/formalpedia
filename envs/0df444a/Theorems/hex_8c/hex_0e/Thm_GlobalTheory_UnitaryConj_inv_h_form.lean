-- Prove2me | Theorems.hex_8c.hex_0e.Thm_GlobalTheory_UnitaryConj_inv_h_form
-- name    : GlobalTheory.UnitaryConj.inv_h_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:04.756142+00:00
-- url     : https://prove2.me/theorems/8c0ef936-ec02-5042-b9f6-6508007626c5
-- title:
--   Unitary Conj: inv h form
-- statement:
--   The Unitary Conj construction uses the inv h form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryConjIffExistsCentralizerNorm.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryConjIffExistsCentralizerNorm.lean#L8-L12

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_26.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryConjIffExistsCentralizerNorm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open GlobalTheory GlobalTheory.UnitaryConj

theorem GlobalTheory.UnitaryConj.inv_h_form {K : Type} [Field K] (σ : K →+* K) {n : ℕ} (h : GL (Fin n) K) :
    (h.val * cT σ h.val)⁻¹ = cT σ (h⁻¹).val * (h⁻¹).val := by sorry
