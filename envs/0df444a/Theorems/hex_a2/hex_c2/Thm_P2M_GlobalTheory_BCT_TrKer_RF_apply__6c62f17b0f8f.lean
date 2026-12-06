-- Prove2me | Theorems.hex_a2.hex_c2.Thm_P2M_GlobalTheory_BCT_TrKer_RF_apply__6c62f17b0f8f
-- name    : P2M_GlobalTheory_BCT_TrKer_RF_apply__6c62f17b0f8f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:15.723414+00:00
-- url     : https://prove2.me/theorems/a2c2d27a-1f6a-553a-87d1-fde8458017f8
-- title:
--   P2 M Global Theory BCT Tr Ker RF apply  6c62f17b0f8f: P2 M Global Theory BCT Tr Ker RF apply  6c62f17b0f8f
-- statement:
--   The P2 M Global Theory BCT Tr Ker RF apply  6c62f17b0f8f construction uses the P2 M Global Theory BCT Tr Ker RF apply  6c62f17b0f8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorCommuteWeightVectorFunctionE.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorCommuteWeightVectorFunctionE.lean#L25-L25

import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_66.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeOperatorCommuteWeightVectorFunctionE
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_BCT_TrKer_RF_apply__6c62f17b0f8f (x : finU E n) (φ : UA E n → ℂ) (g : UA E n) : RF E n x φ g = φ (g * x.1) := by sorry

alias «GlobalTheory».«BCT».«TrKer».«RF_apply'» := P2M_GlobalTheory_BCT_TrKer_RF_apply__6c62f17b0f8f
