-- Prove2me | Theorems.hex_86.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_memLp_muG_of_haar
-- name    : ReciprocityTheory.ChartRestriction.DS.memLp_muG_of_haar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:17:39.886909+00:00
-- url     : https://prove2.me/theorems/86ed3db8-414a-40ae-ab4b-083934e81e34
-- title:
--   DS: mem Lp mu G of haar
-- statement:
--   The DS construction uses the mem Lp mu G of haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/MeasurePreservingMulRight.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/MeasurePreservingMulRight.lean#L57-L61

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

theorem ReciprocityTheory.ChartRestriction.DS.memLp_muG_of_haar (ε : Fin n → Bool) {X : Type*} [NormedAddCommGroup X]
    (F : Matrix (Fin n) (Fin n) ℂ → X) (p : ENNReal)
    (hF : ∀ μ : Measure (S7.UJ ε), μ.IsHaarMeasure → MemLp (fun g : S7.UJ ε => F (S7.toM g)) p μ) :
    MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) p (Formalism.REAL.muG ε) := by sorry
