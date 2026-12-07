-- Prove2me | Theorems.hex_9f.hex_9b.Thm_GlobalTheory_CxForm_HermSeq_isPull_self
-- name    : GlobalTheory.CxForm.HermSeq.isPull_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:16:29.273815+00:00
-- url     : https://prove2.me/theorems/9f9b537b-e758-5f7e-8d09-da4873945979
-- title:
--   Herm Seq: is Pull self
-- statement:
--   The Herm Seq construction uses the is Pull self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsTypeIsRealConst.lean#L321-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsTypeIsRealConst.lean#L321-L323

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec chernPoly)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.CxForm
open GlobalTheory.CxForm.HermSeq
variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n n' r s : ℕ} {A : HolAtlas M n} {A' : HolAtlas M' n'}

theorem GlobalTheory.CxForm.HermSeq.isPull_self (T : HermSeq A r s) : T.IsPull T id := by sorry
