-- Prove2me | Theorems.hex_c5.hex_42.Thm_P2M_GlobalTheory_UnitaryClasses_cT_units__2c960b97f0dd
-- name    : P2M_GlobalTheory_UnitaryClasses_cT_units__2c960b97f0dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:14:21.56518+00:00
-- url     : https://prove2.me/theorems/c5426c0f-cf0e-5c71-a4fa-77c7fb59ca5d
-- title:
--   P2 M Global Theory Unitary Classes c T units  2c960b97f0dd: P2 M Global Theory Unitary Classes c T units  2c960b97f0dd
-- statement:
--   The P2 M Global Theory Unitary Classes c T units  2c960b97f0dd construction uses the P2 M Global Theory Unitary Classes c T units  2c960b97f0dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CTUnitsLeft.lean#L30-L31

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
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
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {K : Type} [Field K] (σ : K →+* K) {n : ℕ}

theorem P2M_GlobalTheory_UnitaryClasses_cT_units__2c960b97f0dd (k : GL (Fin n) K) : cT σ k.val * cT σ (k⁻¹).val = 1 := by sorry

alias «GlobalTheory».«UnitaryClasses».«cT_units'» := P2M_GlobalTheory_UnitaryClasses_cT_units__2c960b97f0dd
