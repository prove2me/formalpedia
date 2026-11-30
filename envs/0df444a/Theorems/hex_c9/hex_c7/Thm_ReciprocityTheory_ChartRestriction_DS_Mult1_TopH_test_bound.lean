-- Prove2me | Theorems.hex_c9.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_test_bound
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.test_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:29:48.053405+00:00
-- url     : https://prove2.me/theorems/c9c781ed-a922-4eaf-88fe-d910e98ef581
-- title:
--   Top H: test bound
-- statement:
--   The Top H construction uses the test bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L48-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/SigIntIntegrable.lean#L48-L66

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.test_bound {φ : Mat k r → ℂ} (hφ : IsTestG φ) :
    ∃ K : Set (Mat k r), IsCompact K ∧ ∃ M : ℝ, 0 ≤ M ∧ ∃ R : ℝ, 0 ≤ R ∧ (∀ x ∈ K, gN x ≤ R) ∧
      ∀ x ∈ GV k r, ‖φ x‖ ≤ M * K.indicator 1 x := by sorry
