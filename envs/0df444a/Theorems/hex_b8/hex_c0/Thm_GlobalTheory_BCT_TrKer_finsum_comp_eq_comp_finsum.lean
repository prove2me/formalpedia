-- Prove2me | Theorems.hex_b8.hex_c0.Thm_GlobalTheory_BCT_TrKer_finsum_comp_eq_comp_finsum
-- name    : GlobalTheory.BCT.TrKer.finsum_comp_eq_comp_finsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:06:41.832978+00:00
-- url     : https://prove2.me/theorems/b8c06c95-77a6-5df1-8db8-3bfe9b2aabdf
-- title:
--   Tr Ker: finsum comp eq comp finsum
-- statement:
--   The Tr Ker construction uses the finsum comp eq comp finsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorCommuteWeightVectorFunctionE.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryHeckeOperatorCommuteWeightVectorFunctionE.lean#L9-L21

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

theorem GlobalTheory.BCT.TrKer.finsum_comp_eq_comp_finsum {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : V →ₗ[ℂ] W) (g : ι → W →ₗ[ℂ] W) (h : ι → V →ₗ[ℂ] V) (hc : ∀ i, g i ∘ₗ T = T ∘ₗ h i)
    (hs : ∀ i, g i = 0 ↔ h i = 0) : (∑ᶠ i, g i) ∘ₗ T = T ∘ₗ ∑ᶠ i, h i := by sorry
