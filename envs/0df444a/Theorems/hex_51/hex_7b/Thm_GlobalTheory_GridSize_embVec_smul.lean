-- Prove2me | Theorems.hex_51.hex_7b.Thm_GlobalTheory_GridSize_embVec_smul
-- name    : GlobalTheory.GridSize.embVec_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:52:00.533398+00:00
-- url     : https://prove2.me/theorems/517bfc6e-f21f-4983-b66d-c3aeead80364
-- title:
--   Grid Size: emb Vec smul
-- statement:
--   The Grid Size construction uses the emb Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L1NormRowBlockLeadingMinorProductLe.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/L1NormRowBlockLeadingMinorProductLe.lean#L81-L82

import Mathlib
import Definitions.hex_7c.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_PerpVecPerpSt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_49.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_FormPerpVectorMemOfIntegral
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField
open GlobalTheory GlobalTheory.GridSize
open GlobalTheory.Harm GlobalTheory.MvPoly
variable {E : Type*} [CommRing E] {κ : Type*} [Fintype κ]
omit [Fintype κ]

theorem GlobalTheory.GridSize.embVec_smul (τ : E →+* ℂ) (x : E) (v : κ → E) : embVec τ (x • v) = τ x • embVec τ v := by sorry
