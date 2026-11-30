-- Prove2me | Theorems.hex_d7.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_hasDerivAt_curveL
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.hasDerivAt_curveL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:52:40.130426+00:00
-- url     : https://prove2.me/theorems/d7b88222-45ed-47e5-968e-1108fca29c6e
-- title:
--   Inv CC: has Deriv At curve L
-- statement:
--   The Inv CC construction uses the has Deriv At curve L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L262-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L262-L263

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.hasDerivAt_curveL (g X : Mat k r) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) * g) (-(X * g)) 0 := by sorry
