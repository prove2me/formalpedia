-- Prove2me | Theorems.hex_70.hex_28.Thm_GlobalTheory_GoodMetric_ChernLin_ofReal_mul_eq
-- name    : GlobalTheory.GoodMetric.ChernLin.ofReal_mul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:02:52.667246+00:00
-- url     : https://prove2.me/theorems/7028bfa7-247e-5cb0-b495-54c9a431c84f
-- title:
--   Chern Lin: of Real mul eq
-- statement:
--   The Chern Lin construction uses the of Real mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasChernIntegralLinearOfDensityEqSum.lean#L162-L164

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

theorem GlobalTheory.GoodMetric.ChernLin.ofReal_mul_eq (u v : ℝ) (hu : 0 ≤ u) :
    ENNReal.ofReal u * ENNReal.ofReal v = ENNReal.ofReal (u * max v 0) := by sorry
