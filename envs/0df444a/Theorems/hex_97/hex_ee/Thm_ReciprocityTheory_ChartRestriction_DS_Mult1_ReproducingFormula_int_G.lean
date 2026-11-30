-- Prove2me | Theorems.hex_97.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_int_G
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.int_G
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:24.176572+00:00
-- url     : https://prove2.me/theorems/97ee1f3a-552f-5d7c-becc-c97de21c72cd
-- title:
--   Reproducing Formula: int G
-- statement:
--   The Reproducing Formula construction uses the int G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L52-L59

import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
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
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.int_G (hGI : GNIntSharp) (μ : Measure (Mt k r)) (hμ : IsHaarOn (GV k r) μ) {b : ℝ} (hb : AB k r ≤ b) :
    Integrable (fun y : Mt k r => gN (Matrix.of y) ^ (-b)) μ := by sorry
