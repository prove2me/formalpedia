-- Prove2me | Theorems.hex_81.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_meas_Sab
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.meas_Sab
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:37:31.912872+00:00
-- url     : https://prove2.me/theorems/814950e3-d79c-5842-bb5c-0c53f55d858b
-- title:
--   Sym B: meas Sab
-- statement:
--   The Sym B construction uses the meas Sab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L48-L52

import Definitions.hex_de.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BigCellCommuteFrameElement
import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.meas_Sab (a b : Mat k r) : Measurable (Sab (k := k) (r := r) a b) := by sorry
