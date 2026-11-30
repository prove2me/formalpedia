-- Prove2me | Theorems.hex_69.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_herm_basisVec_e0
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.herm_basisVec_e0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:11.983876+00:00
-- url     : https://prove2.me/theorems/69ec4291-0980-5c6e-b5c5-9bbe337ec6de
-- title:
--   A: herm basis Vec e0
-- statement:
--   The A construction uses the herm basis Vec e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L24-L30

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.herm_basisVec_e0 (j : Fin (2 * (1 + r') + k + 1)) :
    herm (Hpk k (1 + r')) (bvec j) (e0 k r') = if j = nhLst k r' then 1 else 0 := by sorry
