-- Prove2me | Theorems.hex_c2.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_integrable_muG_of_haar
-- name    : ReciprocityTheory.ChartRestriction.DS.integrable_muG_of_haar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:26:21.048157+00:00
-- url     : https://prove2.me/theorems/c29f8911-0eaa-5164-8101-50961235693d
-- title:
--   DS: integrable mu G of haar
-- statement:
--   The DS construction uses the integrable mu G of haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/MeasurePreservingMulRight.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/MeasurePreservingMulRight.lean#L63-L67

import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d9.hex_19.Def_Formalism_RealPlaceAnalysis_SmoothVectorGrowthBound
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.integrable_muG_of_haar (ε : Fin n → Bool) {X : Type*} [NormedAddCommGroup X]
    (F : Matrix (Fin n) (Fin n) ℂ → X)
    (hF : ∀ μ : Measure (S7.UJ ε), μ.IsHaarMeasure → Integrable (fun g : S7.UJ ε => F (S7.toM g)) μ) :
    Integrable (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) (Formalism.REAL.muG ε) := by sorry
