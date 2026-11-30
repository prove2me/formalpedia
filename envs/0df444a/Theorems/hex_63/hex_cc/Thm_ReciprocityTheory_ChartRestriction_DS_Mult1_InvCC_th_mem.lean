-- Prove2me | Theorems.hex_63.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_th_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.th_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:59:06.092044+00:00
-- url     : https://prove2.me/theorems/63cc1f0c-2d14-5b22-8c1d-1f7af5558fa6
-- title:
--   Inv CC: th mem
-- statement:
--   The Inv CC construction uses the th mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L210-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCCB.lean#L210-L210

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.th_mem {g : Mat k r} (hg : g ∈ GV k r) : th k r γ g ∈ GV k r := by sorry
