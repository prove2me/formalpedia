-- Prove2me | Theorems.hex_c5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_DX_contDiff
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.DX_contDiff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:19.57818+00:00
-- url     : https://prove2.me/theorems/c58f34f2-390d-5a69-be91-4ab37dc87ec4
-- title:
--   Smooth A: DX cont Diff
-- statement:
--   The Smooth A construction uses the DX cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L55-L56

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.DX_contDiff {Φ : Mat k r → ℂ} (hΦ : ContDiff ℝ ninf Φ) (X : Mat k r) : ContDiff ℝ ninf (DX X Φ) := by sorry
