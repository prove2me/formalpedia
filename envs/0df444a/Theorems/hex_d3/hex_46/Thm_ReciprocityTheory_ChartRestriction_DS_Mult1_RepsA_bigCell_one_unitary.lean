-- Prove2me | Theorems.hex_d3.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_RepsA_bigCell_one_unitary
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.bigCell_one_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:50:04.270445+00:00
-- url     : https://prove2.me/theorems/d3466eb5-a7f7-59ef-aae7-debbb582484d
-- title:
--   Reps A: big Cell one unitary
-- statement:
--   The Reps A construction uses the big Cell one unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JRepsA.lean#L143-L160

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.bigCell_one_unitary (c : Fin r → ℂ) (hc : ∀ a, c a ≠ 0) :
    (bigCell k r c 1)ᴴ * Hpk k r * bigCell k r c 1 = Hpk k r := by sorry
