-- Prove2me | Theorems.hex_7b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_CkOn_mono
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:59.39229+00:00
-- url     : https://prove2.me/theorems/7be4df3c-3c24-5e7b-b008-d443b6ea7527
-- title:
--   Inv CC: Ck On mono
-- statement:
--   The Inv CC construction uses the Ck On mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L337-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L337-L341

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.CkOn_mono {m m' : ℕ} (h : m' ≤ m) {f : Mat k r → ℂ} (hf : CkOn (m : ℕ∞) (GV k r) f) :
    CkOn (m' : ℕ∞) (GV k r) f := by sorry
