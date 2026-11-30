-- Prove2me | Theorems.hex_59.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_first_pointwise_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.first_pointwise_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:00:55.044967+00:00
-- url     : https://prove2.me/theorems/5972c466-fa01-586c-9a14-dc963bd6a5ae
-- title:
--   Reproducing Formula: first pointwise bound
-- statement:
--   The Reproducing Formula construction uses the first pointwise bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L14-L33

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.first_pointwise_bound (hCG : IsClosedSubgroup (GV k r)) (hL : ∀ g ∈ GV k r, 1 ≤ gN g) {a : ℝ} (ha : 0 ≤ a)
    {s y : Mat k r} (hs : s ∈ GV k r) (hy : y ∈ GV k r) {c1 c2 C1 C2 : ℝ}
    (h1 : c1 ≤ C1 * gN y ^ (-a)) (h2 : c2 ≤ C2 * gN (s * y) ^ (-a)) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) :
    c1 * c2 ≤ C1 * C2 * KH k r ^ (a / 2) * (gN y ^ (-(a / 2)) * gN s ^ (-(a / 2))) := by sorry
