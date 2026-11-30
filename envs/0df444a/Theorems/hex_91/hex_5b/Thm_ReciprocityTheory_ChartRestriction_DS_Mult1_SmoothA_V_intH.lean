-- Prove2me | Theorems.hex_91.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_intH
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_intH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:50:22.51704+00:00
-- url     : https://prove2.me/theorems/915bfbb8-f706-5c8b-ba69-f446f4c2165d
-- title:
--   Smooth A: V int H
-- statement:
--   The Smooth A construction uses the V int H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L405-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L405-L408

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_intH {Ψ : Mat k r → ℂ} (hc : Continuous Ψ) (hs : HasCompactSupport Ψ) {h : Mat k r}
    (hh : h ∈ GV k r) :
    Integrable (fun x : Mt k r => Ψ (Matrix.of x) • X.σ (h * Matrix.of x) X.w) D.μG := by sorry
