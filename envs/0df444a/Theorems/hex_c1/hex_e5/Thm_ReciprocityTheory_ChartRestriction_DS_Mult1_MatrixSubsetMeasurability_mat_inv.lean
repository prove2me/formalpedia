-- Prove2me | Theorems.hex_c1.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MatrixSubsetMeasurability_mat_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.mat_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:00:27.13099+00:00
-- url     : https://prove2.me/theorems/c1e5390a-7ce3-5fed-a598-aa77dde797ed
-- title:
--   Matrix Subset Measurability: mat inv
-- statement:
--   The Matrix Subset Measurability construction uses the mat inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoWA.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JDichoWA.lean#L35-L35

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
variable {hU : IsClosedSubgroup U}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MatrixSubsetMeasurability.mat_inv (a : SG hU) : mat a⁻¹ = (mat a)⁻¹ := by sorry
