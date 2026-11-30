-- Prove2me | Theorems.hex_60.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_row
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_row
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:00:51.177057+00:00
-- url     : https://prove2.me/theorems/60cab09c-b995-5d93-aa02-2b9a74a77f13
-- title:
--   A: nh row
-- statement:
--   The A construction uses the nh row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L81-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L81-L89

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_row (x : HPar k r') (n' : Mat k r') (p q : Fin (2 * (1 + r') + k + 1)) (hp : p ≠ nhFst k r') :
    (heis0 k r' x * ιLev k 1 r' n') p q =
      ιLev k 1 r' n' p q + liftVec k 1 r' x.1 p * ιLev k 1 r' n' (nhLst k r') q := by sorry
