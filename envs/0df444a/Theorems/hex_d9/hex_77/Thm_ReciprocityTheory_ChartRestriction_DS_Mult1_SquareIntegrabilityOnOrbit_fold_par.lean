-- Prove2me | Theorems.hex_d9.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_fold_par
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.fold_par
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:58.673545+00:00
-- url     : https://prove2.me/theorems/d9773663-b168-5a46-957d-9944eea25391
-- title:
--   Square Integrability On Orbit: fold par
-- statement:
--   The Square Integrability On Orbit construction uses the fold par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/WeightedL1OfL2.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/WeightedL1OfL2.lean#L18-L24

import Definitions.hex_82.hex_b8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MeasurableBetGm
import Definitions.hex_32.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproB
import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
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
open scoped ENNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.fold_par (D : RealPlaceData k r Wp Wp) {ν : Measure (Mt k r)} (hν : Formalism.MainNotions.S.IsQuotMeas D.μG (muS D) ν)
    (f : Mt k r → ℝ≥0∞) (hf : Measurable f) : ∫⁻ x, f x ∂D.μG = ∫⁻ x, orbL D f x ∂ν := by sorry
