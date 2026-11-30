-- Prove2me | Theorems.hex_7d.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymB_cont_lmul
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.cont_lmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:40:05.329606+00:00
-- url     : https://prove2.me/theorems/7d7a0696-1b7c-5439-b496-14252f77ad3f
-- title:
--   Sym B: cont lmul
-- statement:
--   The Sym B construction uses the cont lmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/LabApply.lean#L14-L17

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymB.cont_lmul (a : Mat k r) : Continuous (lmulM (k := k) (r := r) a) := by sorry
