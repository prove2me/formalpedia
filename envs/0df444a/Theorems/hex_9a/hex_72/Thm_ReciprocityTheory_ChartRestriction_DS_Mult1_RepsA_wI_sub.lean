-- Prove2me | Theorems.hex_9a.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_wI_sub
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.wI_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:28:49.645058+00:00
-- url     : https://prove2.me/theorems/9a72c1f2-03d8-42a3-8c80-20ad4befcfea
-- title:
--   Reps A: w I sub
-- statement:
--   The Reps A construction uses the w I sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L193-L194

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.wI_sub (j : Fin (k + 1)) : (⟨(wI k r j).val - r, by rw [wI_val']; omega⟩ : Fin (k + 1)) = j := by sorry
