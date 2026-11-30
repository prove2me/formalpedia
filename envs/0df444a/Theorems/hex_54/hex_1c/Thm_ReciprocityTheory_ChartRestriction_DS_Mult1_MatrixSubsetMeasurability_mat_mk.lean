-- Prove2me | Theorems.hex_54.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_mat_mk
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.mat_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:47:05.462733+00:00
-- url     : https://prove2.me/theorems/541c36dc-cbd4-589b-ad8e-c24492de6959
-- title:
--   Matrix Subset Measurability: mat mk
-- statement:
--   The Matrix Subset Measurability construction uses the mat mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoWA.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoWA.lean#L25-L25

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability
variable {k r : ℕ} {U : Set (Mat k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.mat_mk (hU : IsClosedSubgroup U) (A : Mat k r) (hA : A ∈ U) : mat (mk hU A hA) = A := by sorry
