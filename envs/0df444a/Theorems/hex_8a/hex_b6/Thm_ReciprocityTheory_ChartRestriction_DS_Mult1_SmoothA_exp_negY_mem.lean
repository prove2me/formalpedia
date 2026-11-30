-- Prove2me | Theorems.hex_8a.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_negY_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_negY_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:50:31.279334+00:00
-- url     : https://prove2.me/theorems/8ab61550-2ee8-5468-a740-b5e646162e47
-- title:
--   Smooth A: exp neg Y mem
-- statement:
--   The Smooth A construction uses the exp neg Y mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothA.lean#L169-L173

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_negY_mem {Y : Mat k r} (hY : inLie k r Y) (t : ℝ) : NormedSpace.exp (t • (-Y)) ∈ GV k r := by sorry
