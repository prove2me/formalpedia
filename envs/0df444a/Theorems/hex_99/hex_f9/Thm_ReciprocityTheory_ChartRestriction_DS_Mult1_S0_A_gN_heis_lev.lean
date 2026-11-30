-- Prove2me | Theorems.hex_99.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_gN_heis_lev
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.gN_heis_lev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:49:57.283104+00:00
-- url     : https://prove2.me/theorems/99f9e4a4-5c54-56e5-bb9f-db8fc2d218c5
-- title:
--   A: g N heis lev
-- statement:
--   The A construction uses the g N heis lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L171-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean#L171-L189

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.gN_heis_lev (k r' : ℕ) (x : HPar k r') (n' : Mat k r') :
    gN n' ^ 2 + ∑ i, Complex.normSq (x.1 i) + x.2 ^ 2 ≤ gN (heis0 k r' x * ιLev k 1 r' n') ^ 2 := by sorry
