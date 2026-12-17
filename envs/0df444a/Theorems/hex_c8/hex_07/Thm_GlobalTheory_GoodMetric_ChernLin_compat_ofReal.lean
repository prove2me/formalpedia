-- Prove2me | Theorems.hex_c8.hex_07.Thm_GlobalTheory_GoodMetric_ChernLin_compat_ofReal
-- name    : GlobalTheory.GoodMetric.ChernLin.compat_ofReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:13:05.779365+00:00
-- url     : https://prove2.me/theorems/c807efc3-6068-5945-bccf-df6ebc5aedf2
-- title:
--   Chern Lin: compat of Real
-- statement:
--   The Chern Lin construction uses the compat of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L56-L60

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_8a.hex_cb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GoodTopChernForm_2267a0f4d04ce5b1
import Definitions.hex_81.hex_7e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernWeilNumbers_7c26862b2cb28fa4
import Definitions.hex_25.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralOfEqMul
import Definitions.hex_ff.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicInvertibleFrameCoordinates
import Definitions.hex_2a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernDensityFrameIndepChartJacobianFactorStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensityStatement
import Definitions.hex_d0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOnStatement
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasChernIntegralLinearOfDensityEqSum
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry MvPolynomial GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernLin
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ} {κ : Type}
  (e : κ → OpenPartialHomeomorph Y (V n)) (S : Set Y)
variable {e S}

theorem GlobalTheory.GoodMetric.ChernLin.compat_ofReal {f : κ → Y → ℝ}
    (h : ∀ i j y, y ∈ S → y ∈ (e i).source → y ∈ (e j).source → f i y = ‖transDet (e i) (e j) y‖ ^ 2 * f j y)
    (s : ℝ) : Compat e S (fun i y => ENNReal.ofReal (s * f i y)) := by sorry
