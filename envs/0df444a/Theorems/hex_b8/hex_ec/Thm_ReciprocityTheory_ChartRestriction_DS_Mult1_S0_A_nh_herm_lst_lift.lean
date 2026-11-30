-- Prove2me | Theorems.hex_b8.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_herm_lst_lift
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_herm_lst_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:50:30.081903+00:00
-- url     : https://prove2.me/theorems/b8ec6382-7deb-5f6b-956e-4b0d0aeab253
-- title:
--   A: nh herm lst lift
-- statement:
--   The A construction uses the nh herm lst lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L32-L39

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_herm_lst_lift (y : Fin (2 * r' + k + 1) → ℂ) :
    herm (Hpk k (1 + r')) (bvec (nhLst k r')) (liftVec k 1 r' y) = 0 := by sorry
