-- Prove2me | Theorems.hex_aa.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_rep_inv_eq_adjoint
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.rep_inv_eq_adjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:03:58.431204+00:00
-- url     : https://prove2.me/theorems/aa6e133e-667d-443a-88b2-239095ef0db2
-- title:
--   Reproducing Formula: rep inv eq adjoint
-- statement:
--   The Reproducing Formula construction uses the rep inv eq adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L178-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L178-L189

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
open ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.rep_inv_eq_adjoint {U : Set (Matrix (Fin m) (Fin m) ℂ)} {ρ : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
    (hrep : IsCRepOn U ρ) (hiso : ∀ g ∈ U, ∀ v, ‖ρ g v‖ = ‖v‖) {a : Matrix (Fin m) (Fin m) ℂ}
    (ha : a ∈ U) (hai : a⁻¹ ∈ U) (hmul : a * a⁻¹ = 1) :
    ρ a⁻¹ = ContinuousLinearMap.adjoint (ρ a) := by sorry
