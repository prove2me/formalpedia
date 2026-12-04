-- Prove2me | Theorems.hex_ca.hex_ae.Thm_PositivityTheory_ThK_SplitLoc_avg_setIntegral
-- name    : PositivityTheory.ThK.SplitLoc.avg_setIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:11:19.697496+00:00
-- url     : https://prove2.me/theorems/caae3a82-c585-5a70-887b-c2c6af67f206
-- title:
--   Split Loc: avg set Integral
-- statement:
--   The Split Loc construction uses the avg set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L42-L49

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
omit [Group G] [IsTopologicalGroup G]

theorem PositivityTheory.ThK.SplitLoc.avg_setIntegral [SecondCountableTopology G] [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {K S : Set G} (hK : IsCompact K) (hS : IsCompact S) (F : G → G → ℂ) (hF : Continuous (Function.uncurry F)) (I : ℂ)
    (hinv : ∀ x ∈ K, ∫ g in S, F x g ∂μ = I) : (μ.real K : ℂ) * I = ∫ g in S, ∫ x in K, F x g ∂μ ∂μ := by sorry
