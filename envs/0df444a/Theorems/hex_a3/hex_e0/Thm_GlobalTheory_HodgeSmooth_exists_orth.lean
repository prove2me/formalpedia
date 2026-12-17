-- Prove2me | Theorems.hex_a3.hex_e0.Thm_GlobalTheory_HodgeSmooth_exists_orth
-- name    : GlobalTheory.HodgeSmooth.exists_orth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:22:30.567721+00:00
-- url     : https://prove2.me/theorems/a3e0c56d-347b-5941-a47d-4ea1ecb99e71
-- title:
--   Hodge Smooth: exists orth
-- statement:
--   The Hodge Smooth construction uses the exists orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricUniformisationSmoothOnInterior.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricUniformisationSmoothOnInterior.lean#L54-L79

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricOnSet
import Definitions.hex_35.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformizedFamilyChartIndex
import Definitions.hex_52.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFamilyChartDomain
import Definitions.hex_51.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedComplexPointOfEigenFrameOffBoundary
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodFamilyChartHolomorphic
import Definitions.hex_b4.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGramNearPoint
import Definitions.hex_fe.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComponentEqOfMatchedLatticesMarkings
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.FrameNormLie GlobalTheory.ShFam GlobalTheory.LieBase
open scoped ComplexOrder ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HodgeSmooth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.HodgeSmooth.exists_orth {U : Formalism.L2.PjFree.Unf Xo c σ r} (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U)
    {y : CxPts (genStr Z) σ} (hy : ¬ LiesIn y (genBd Z)) :
    ∃ (k : U.Comp) (x : (U.X k).dom), IsOrth (U.X k) x.1 ∧ cxPt Z (U.un k x) = y := by sorry
