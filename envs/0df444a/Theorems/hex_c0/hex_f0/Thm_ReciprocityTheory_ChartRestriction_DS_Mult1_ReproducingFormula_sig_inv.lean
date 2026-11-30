-- Prove2me | Theorems.hex_c0.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_sig_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.sig_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:05:11.771901+00:00
-- url     : https://prove2.me/theorems/c0f06c51-8331-4708-9da2-ac6665ab6b34
-- title:
--   Reproducing Formula: sig inv
-- statement:
--   The Reproducing Formula construction uses the sig inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L198-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L198-L200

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
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.sig_inv (X : SigData k r) (hCG : IsClosedSubgroup (GV k r)) {x : Mat k r} (hx : x ∈ GV k r) :
    X.σ x⁻¹ = ContinuousLinearMap.adjoint (X.σ x) := by sorry
