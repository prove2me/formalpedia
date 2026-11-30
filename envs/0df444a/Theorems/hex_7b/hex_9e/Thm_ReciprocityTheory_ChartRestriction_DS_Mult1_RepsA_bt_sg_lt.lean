-- Prove2me | Theorems.hex_7b.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_bt_sg_lt
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.bt_sg_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:08:49.392371+00:00
-- url     : https://prove2.me/theorems/7b9e7ad9-ebf2-4c89-871e-4d351d27002c
-- title:
--   Reps A: bt sg lt
-- statement:
--   The Reps A construction uses the bt sg lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L110-L115

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.bt_sg_lt (c : Fin r → ℂ) {j : Fin (2 * r + k + 1)} (hj : j.val < r) :
    bt k r c (sg k r j) = (star (c ⟨j.val, hj⟩))⁻¹ := by sorry
