-- Prove2me | Theorems.hex_d2.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_negY_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_negY_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:25.818518+00:00
-- url     : https://prove2.me/theorems/d248b5ff-534e-5d44-a321-de9494991885
-- title:
--   Smooth A: exp neg Y inv
-- statement:
--   The Smooth A construction uses the exp neg Y inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L166-L167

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_negY_inv (Y : Mat k r) (t : ℝ) : (NormedSpace.exp (t • (-Y)))⁻¹ = NormedSpace.exp (t • Y) := by sorry
