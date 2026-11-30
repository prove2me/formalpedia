-- Prove2me | Theorems.hex_67.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_representation_continuousOn_product
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.representation_continuousOn_product
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:49:33.206217+00:00
-- url     : https://prove2.me/theorems/67d410de-bf3c-5b02-b846-1252e5baad2f
-- title:
--   Reproducing Formula: representation continuous On product
-- statement:
--   The Reproducing Formula construction uses the representation continuous On product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproB.lean#L106-L110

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
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.representation_continuousOn_product (X : SigData k r) (z : Fin (2 * r + k + 1) → ℂ) (hCG : IsClosedSubgroup (GV k r)) (x : X.Hs) :
    ContinuousOn (fun q : Mt k r × (Mt k r × Mt k r) => X.σ (Matrix.of q.2.2 * Matrix.of q.2.1) x) (EE k r z) := by sorry
