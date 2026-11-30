-- Prove2me | Theorems.hex_4c.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_cont
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.test_cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:28:44.344899+00:00
-- url     : https://prove2.me/theorems/4cf38dda-50b7-4706-9a3d-7517e1202288
-- title:
--   Top H: test cont
-- statement:
--   The Top H construction uses the test cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L41-L46

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.test_cont {φ : Mat k r → ℂ} (hφ : IsTestG φ) : ContinuousOn φ (GV k r) := by sorry
