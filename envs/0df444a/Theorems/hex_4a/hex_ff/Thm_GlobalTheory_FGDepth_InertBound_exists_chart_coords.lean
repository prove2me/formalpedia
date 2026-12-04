-- Prove2me | Theorems.hex_4a.hex_ff.Thm_GlobalTheory_FGDepth_InertBound_exists_chart_coords
-- name    : GlobalTheory.FGDepth.InertBound.exists_chart_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:59:23.147149+00:00
-- url     : https://prove2.me/theorems/4afff7fd-a764-5e8b-ba26-d2843cf9adee
-- title:
--   Inert Bound: exists chart coords
-- statement:
--   The Inert Bound construction uses the exists chart coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContentLeDetDepthAdd.lean#L23-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContentLeDetDepthAdd.lean#L23-L46

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_7c.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtBasisMapGood
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TypicalBasisCoordinates
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ChainLemmaMultivariatePowerSeriesCoordinateForm
import Definitions.hex_71.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBasisChangeInvariaStatement
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentialOperatorDepthIntegralCoordinatesStatement
import Definitions.hex_a0.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFormalGroupDeterminantPowDepthOfRadiiStatement
import Definitions.hex_00.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrameStatement
import Definitions.hex_cd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdGeExpOfLogSumTwoRadiiStatement
import Definitions.hex_c4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentLeDetDepthAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth GlobalTheory.FGDepth.InertBound
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.FGDepth.InertBound.exists_chart_coords {d M : ℕ} (G : LogFGL v d) (Φ Ψ : Fin d → MvPowerSeries (Fin d) C)
    (hΦ0 : ∀ a, constantCoeff (Φ a) = 0) (hΨ0 : ∀ a, constantCoeff (Ψ a) = 0)
    (hΨΦ : ∀ a, subst Ψ (Φ a) = X a) (L : Fin d → MvPowerSeries (Fin M) C)
    (hL : ∀ k, constantCoeff (L k) = 0) :
    ∃ t : Fin d → MvPowerSeries (Fin M) C, (∀ a, constantCoeff (t a) = 0) ∧
      ∀ e, subst t (subst Φ (G.lg e)) = L e := by sorry
