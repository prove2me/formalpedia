-- Prove2me | Theorems.hex_76.hex_b1.Thm_GlobalTheory_ShFam_Hor_LogCh_exists_sections
-- name    : GlobalTheory.ShFam.Hor.LogCh.exists_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:17:07.072681+00:00
-- url     : https://prove2.me/theorems/76b1ba78-aa59-5f7f-9fa1-053ce8d87a14
-- title:
--   Log Ch: exists sections
-- statement:
--   The Log Ch construction uses the exists sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFramedChartExponentialToroidalModel.lean#L128-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFramedChartExponentialToroidalModel.lean#L128-L161

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVarietyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFibreExponentialsNearCentreStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartRescaleFrameChangeStatement
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f7.hex_ce.Thm_GlobalTheory_TupleGlue_exists_sections
import Theorems.hex_9f.hex_11.Thm_GlobalTheory_ZH_GradedCharts_exists_sections
import Theorems.hex_d7.hex_4a.Thm_GlobalTheory_ZH_PowSec_exists_sections
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open Metric
variable {n g r : ℕ}

theorem GlobalTheory.ShFam.Hor.LogCh.exists_sections {ρ₁ : ℝ} (hρ : 0 < ρ₁) {K : (Fin n → ℂ) → Set (Fin g → ℂ)}
    (hK : IsLatFam (ball 0 ρ₁) K) {b : Fin r → Fin g → ℂ} (hb : IsLatBasis (K 0) b) (κ : Fin g → Fin r)
    (hκ : IsUnit (colMat κ b).det) :
    ∃ (ρ : ℝ) (ζ : (Fin n → ℂ) → Fin r → Fin g → ℂ), 0 < ρ ∧ 2 * ρ ≤ ρ₁ ∧ ζ 0 = b ∧
      AnalyticOnNhd ℂ ζ (ball 0 (2 * ρ)) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) (2 * ρ),
        (∀ i, ζ z i ∈ K z) ∧ LinearIndependent ℝ (ζ z) ∧ IsUnit (colMat κ (ζ z)).det := by sorry
