-- Prove2me | Theorems.hex_d2.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_lemB_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.lemB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:54:33.172163+00:00
-- url     : https://prove2.me/theorems/d201f8a3-fa0f-5dcb-94d3-163d8952f67e
-- title:
--   Top H: lem B of
-- statement:
--   The Top H construction uses the lem B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HalfRatioLeSegmentBaseOfStd.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HalfRatioLeSegmentBaseOfStd.lean#L59-L64

import Definitions.hex_db.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MinorsOnOfDD
import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_ef.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HalfRatioLeSegmentBaseOfStd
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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.lemB_of (hIn : UnitaryGroupStructuralFacts) (hXi : XiExists) (D : RealPlaceData k r Wp Wp) {A : ℝ} (hA : AB k r ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ F F' : Mat k r → (Wp →L[ℂ] Wp), InCC A 5 F → InCC A 5 F' →
      beta D F F' = (c : ℂ) * betaInf D F F' := by sorry
