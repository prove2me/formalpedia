-- Prove2me | Theorems.hex_71.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_AB_le_half
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.AB_le_half
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:08.040117+00:00
-- url     : https://prove2.me/theorems/7154578d-62ec-5aa7-88bc-d58bcb8d23ef
-- title:
--   Reproducing Formula: AB le half
-- statement:
--   The Reproducing Formula construction uses the AB le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L154-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L154-L168

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.AB_le_half (k r : ℕ) {a : ℝ} (ha : aM k r ≤ a) : AB k r ≤ a / 2 := by sorry
