-- Prove2me | Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.sig_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:25:02.941965+00:00
-- url     : https://prove2.me/theorems/7dd5a117-0c1f-4cdb-a5f6-bf1c7c1975fe
-- title:
--   Smooth A: sig norm
-- statement:
--   The Smooth A construction uses the sig norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L264-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSmoothB.lean#L264-L265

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
variable {X : SigData k r}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.sig_norm {g : Mat k r} (hg : g ∈ GV k r) (v : X.Hs) : ‖X.σ g v‖ = ‖v‖ := by sorry
