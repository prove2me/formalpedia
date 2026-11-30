-- Prove2me | Theorems.hex_49.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_lie_gbar
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.lie_gbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:55.143471+00:00
-- url     : https://prove2.me/theorems/4974efb7-4487-5b31-99a9-67d8343da925
-- title:
--   Inv CC: lie gbar
-- statement:
--   The Inv CC construction uses the lie gbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L200-L205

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
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det)
include hE
variable (hEG : embWb k r γ ∈ GV k r)
include hEG

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.lie_gbar {X : Mat k r} (hX : inLie k r X) : inLie k r (gbar k r γ X) := by sorry
