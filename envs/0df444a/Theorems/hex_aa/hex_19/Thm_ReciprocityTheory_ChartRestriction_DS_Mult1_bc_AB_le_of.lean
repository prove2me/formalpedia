-- Prove2me | Theorems.hex_aa.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_bc_AB_le_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.bc_AB_le_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:34.240648+00:00
-- url     : https://prove2.me/theorems/aa19c53c-9b35-571b-b570-938c8ecec2e5
-- title:
--   Mult1: bc AB le of
-- statement:
--   The Mult1 construction uses the bc AB le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBeConvA.lean#L62-L69

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_53.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeConvA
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
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.bc_AB_le_of (b : ℝ) (hb : AS k r + 1 ≤ b) : AB k r ≤ b := by sorry
