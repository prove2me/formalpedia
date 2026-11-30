-- Prove2me | Theorems.hex_cf.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_actM_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.actM_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:33:48.27741+00:00
-- url     : https://prove2.me/theorems/cf77db79-dc4f-5d4b-a588-8ed1b848b167
-- title:
--   TDAux: act M smul
-- statement:
--   The TDAux construction uses the act M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/CoefXHasDeriv.lean#L36-L38

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.actM_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ M)
    (c : ℂ) (X : Mat k r) : actM E (c • X) = c • actM E X := by sorry
