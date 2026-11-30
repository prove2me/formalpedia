-- Prove2me | Theorems.hex_64.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_transl
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_transl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:50:32.112754+00:00
-- url     : https://prove2.me/theorems/64926481-f652-5ff9-9bb3-1f3c1c4e871c
-- title:
--   Smooth A: V transl
-- statement:
--   The Smooth A construction uses the V transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L322-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L322-L344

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_transl {Φ : Mat k r → ℂ} (hc : Continuous Φ) (hs : HasCompactSupport Φ) {e : Mat k r}
    (he : e ∈ GV k r) : X.σ e (V D X Φ) = V D X (fun x => Φ (e⁻¹ * x)) := by sorry
