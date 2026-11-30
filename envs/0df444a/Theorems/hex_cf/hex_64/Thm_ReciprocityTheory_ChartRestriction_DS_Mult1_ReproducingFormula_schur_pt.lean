-- Prove2me | Theorems.hex_cf.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_schur_pt
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.schur_pt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:00:36.450618+00:00
-- url     : https://prove2.me/theorems/cf640328-e512-5cbe-a5c7-228a497910dc
-- title:
--   Reproducing Formula: schur pt
-- statement:
--   The Reproducing Formula construction uses the schur pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L228-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L228-L240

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.schur_pt {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    (D : RealPlaceData k r Wp Wp) (X : SigData k r) {d : ℝ} (hd : IsFdegG D X d) (x u : X.Hs) :
    ∫ y : Mt k r, ⟪X.σ (Matrix.of y) X.w, u⟫_ℂ * ⟪x, X.σ (Matrix.of y) X.w⟫_ℂ ∂D.μG = ⟪x, u⟫_ℂ / (d : ℂ) := by sorry
