-- Prove2me | Theorems.hex_d1.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_orb_wt_lt_top
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.orb_wt_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:58.895796+00:00
-- url     : https://prove2.me/theorems/d1d21343-1d44-5ffd-b4f1-dc45d6ccb9da
-- title:
--   Square Integrability On Orbit: orb wt lt top
-- statement:
--   The Square Integrability On Orbit construction uses the orb wt lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/WeightedL1OfL2.lean#L66-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/WeightedL1OfL2.lean#L66-L105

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit.orb_wt_lt_top (h : UnitaryGroupStructuralFacts) (D : RealPlaceData k r Wp Wp) (hD : IsDiag D) :
    ∫⁻ x, orbL D wt x * wt x ∂D.μG < ∞ := by sorry
