-- Prove2me | Theorems.hex_bf.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_inv_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_inv_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:21.760647+00:00
-- url     : https://prove2.me/theorems/bfc61594-e0f3-52d6-8b32-412e73187ff7
-- title:
--   Smooth A: exp inv eq
-- statement:
--   The Smooth A construction uses the exp inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L162-L164

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_inv_eq (Y : Mat k r) (t : ℝ) :
    (NormedSpace.exp (t • Y))⁻¹ = NormedSpace.exp (t • (-Y)) := by sorry
