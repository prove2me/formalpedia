-- Prove2me | Theorems.hex_bc.hex_e0.Thm_GlobalTheory_ModelMetricReg_contDiff_adjugate_apply
-- name    : GlobalTheory.ModelMetricReg.contDiff_adjugate_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:31:17.103492+00:00
-- url     : https://prove2.me/theorems/bce0a3b5-f63a-5f0f-9d98-6f652b3320b0
-- title:
--   Model Metric Reg: cont Diff adjugate apply
-- statement:
--   The Model Metric Reg construction uses the cont Diff adjugate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainModelMetricContDiffAtAndIsUnit.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedDomainModelMetricContDiffAtAndIsUnit.lean#L27-L34

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChange
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelMetricContDiffAtAndIsUnit
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx
open scoped Matrix
open GlobalTheory GlobalTheory.ModelMetricReg
open scoped ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.ModelMetricReg.contDiff_adjugate_apply {m : Type*} [Fintype m] [DecidableEq m] {k : WithTop ℕ∞}
    {F : E → Matrix m m ℂ} (hF : ∀ a b, ContDiff ℝ k (fun x => F x a b)) (i j : m) :
    ContDiff ℝ k (fun x => (F x).adjugate i j) := by sorry
