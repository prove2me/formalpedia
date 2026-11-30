-- Prove2me | Theorems.hex_66.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_coefX_cp
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.coefX_cp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:33:47.436774+00:00
-- url     : https://prove2.me/theorems/66484f53-6ab7-5ba6-abbc-f7bd1279569c
-- title:
--   TDAux: coef X cp
-- statement:
--   The TDAux construction uses the coef X cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L258-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L258-L268

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.coefX_cp (σ : Mat k r → (H →L[ℂ] H)) {D : Submodule ℂ H}
    (E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D) (x₀ g : Mat k r) (w : H) (m : D)
    (a b : Fin (2 * r + k + 1)) :
    coefX σ x₀ w ((actM E (Formalism.REAL.cpart1 ε (Matrix.single a b 1)) m : D) : H) g +
      Complex.I * coefX σ x₀ w ((actM E (Formalism.REAL.cpart2 ε (Matrix.single a b 1)) m : D) : H) g =
      coefX σ x₀ w ((E a b m : D) : H) g := by sorry
