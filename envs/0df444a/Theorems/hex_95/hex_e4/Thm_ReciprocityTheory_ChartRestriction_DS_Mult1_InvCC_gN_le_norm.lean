-- Prove2me | Theorems.hex_95.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_gN_le_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gN_le_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:51:43.813136+00:00
-- url     : https://prove2.me/theorems/95e40420-4749-5de9-b312-4802f2e61fa3
-- title:
--   Inv CC: g N le norm
-- statement:
--   The Inv CC construction uses the g N le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L197-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCC.lean#L197-L210

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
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
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gN_le_norm (A : Mat k r) : gN A ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖A‖ := by sorry
