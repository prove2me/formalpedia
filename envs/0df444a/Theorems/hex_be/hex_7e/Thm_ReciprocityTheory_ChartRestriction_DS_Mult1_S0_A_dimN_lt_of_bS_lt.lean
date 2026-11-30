-- Prove2me | Theorems.hex_be.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_dimN_lt_of_bS_lt
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.dimN_lt_of_bS_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:50:16.724373+00:00
-- url     : https://prove2.me/theorems/be7e41b9-3c13-53de-b2fe-9adf18260426
-- title:
--   A: dim N lt of b S lt
-- statement:
--   The A construction uses the dim N lt of b S lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L51-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SIntFinA.lean#L51-L60

import Definitions.hex_31.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_NIntAtZero
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_11.hex_a7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SIntFinA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.dimN_lt_of_bS_lt {k r : ℕ} {b : ℝ} (hb : bS k r < b) : (dimN k r : ℝ) < b := by sorry
