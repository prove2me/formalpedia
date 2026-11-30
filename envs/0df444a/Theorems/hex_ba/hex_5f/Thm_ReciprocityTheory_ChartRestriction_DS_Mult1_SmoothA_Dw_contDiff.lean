-- Prove2me | Theorems.hex_ba.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_Dw_contDiff
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.Dw_contDiff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:32.99774+00:00
-- url     : https://prove2.me/theorems/ba5f0b6e-0401-5597-a497-b8e6d180251c
-- title:
--   Smooth A: Dw cont Diff
-- statement:
--   The Smooth A construction uses the Dw cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L67-L69

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.Dw_contDiff {Φ : Mat k r → ℂ} (hΦ : ContDiff ℝ ninf Φ) : ∀ l : List (Mat k r), ContDiff ℝ ninf (Dw l Φ)
  := by sorry
