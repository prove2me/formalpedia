-- Prove2me | Theorems.hex_56.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_LdV_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.LdV_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:59:09.3073+00:00
-- url     : https://prove2.me/theorems/5606418d-75d5-52ee-a608-314310ceaac3
-- title:
--   Inv CC: Ld V eq
-- statement:
--   The Inv CC construction uses the Ld V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L293-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L293-L310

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.LdV_eq {f f' : Mat k r → ℂ} {U : Set (Mat k r)} (hU : IsOpen U) {g : Mat k r} (hgU : g ∈ U)
    (hg : g ∈ GV k r) (hd : DifferentiableAt ℝ f' g) (hff : ∀ h ∈ U, h ∈ GV k r → f h = f' h)
    {X : Mat k r} (hX : inLie k r X) : LdV X f g = fderiv ℝ f' g (-(X * g)) := by sorry
