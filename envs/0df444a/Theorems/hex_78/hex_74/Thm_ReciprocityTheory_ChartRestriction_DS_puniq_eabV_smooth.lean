-- Prove2me | Theorems.hex_78.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_eabV_smooth
-- name    : ReciprocityTheory.ChartRestriction.DS.puniq_eabV_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:59:07.625969+00:00
-- url     : https://prove2.me/theorems/78746e81-9d34-5bd1-b3de-2ab4fe5f6d52
-- title:
--   DS: puniq eab V smooth
-- statement:
--   The DS construction uses the puniq eab V smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PuniqSmoothAddSmul.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PuniqSmoothAddSmul.lean#L69-L73

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul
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
open scoped ContDiff NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem ReciprocityTheory.ChartRestriction.DS.puniq_eabV_smooth (a b : Fin n) {φ : Matrix (Fin n) (Fin n) ℂ → E}
    (hφ : Formalism.REAL.SmoothOnGV ε φ) : Formalism.REAL.SmoothOnGV ε (Formalism.REAL.EabV ε a b φ) := by sorry
