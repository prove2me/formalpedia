-- Prove2me | Theorems.hex_c5.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_iota_lst_row
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_iota_lst_row
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:00:49.140807+00:00
-- url     : https://prove2.me/theorems/c5ca1a85-0610-57b5-abd8-c7393588a797
-- title:
--   A: nh iota lst row
-- statement:
--   The A construction uses the nh iota lst row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L54-L61

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_iota_lst_row (n' : Mat k r') (q : Fin (2 * (1 + r') + k + 1)) :
    ιLev k 1 r' n' (nhLst k r') q = if q = nhLst k r' then 1 else 0 := by sorry
