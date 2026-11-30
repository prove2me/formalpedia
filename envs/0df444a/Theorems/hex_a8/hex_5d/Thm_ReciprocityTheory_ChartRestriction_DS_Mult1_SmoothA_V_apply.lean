-- Prove2me | Theorems.hex_a8.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:03:01.46874+00:00
-- url     : https://prove2.me/theorems/a85d9690-02d3-5615-8dc2-8c811a391986
-- title:
--   Smooth A: V apply
-- statement:
--   The Smooth A construction uses the V apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L311-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L311-L320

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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (D : RealPlaceData k r Wp Wq) (X : SigData k r)
variable {D X}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_apply {Φ : Mat k r → ℂ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) {g : Mat k r}
    (hg : g ∈ GV k r) :
    X.σ g (V D X Φ) = ∫ x : Mt k r, Φ (Matrix.of x) • X.σ (g * Matrix.of x) X.w ∂D.μG := by sorry
