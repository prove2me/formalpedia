-- Prove2me | Theorems.hex_56.hex_27.Thm_GlobalTheory_FrameGam_gram_frPt
-- name    : GlobalTheory.FrameGam.gram_frPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:49:27.474586+00:00
-- url     : https://prove2.me/theorems/56276ee8-1568-5cdb-9e28-dc44df3a9087
-- title:
--   Frame Gam: gram fr Pt
-- statement:
--   The Frame Gam construction uses the gram fr Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupAction.lean#L260-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramInvariantUnderGroupAction.lean#L260-L309

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_5c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PeriodTorusIsTorusAtFrame
import Definitions.hex_4e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodCoordinatesQuadraticRelationStatement
import Definitions.hex_20.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateStatement
import Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffinePeriodCoordinateConjStatement
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixOfLatticeEndomorphismStatement
import Definitions.hex_4d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneOfTraceFormPreservedStatement
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TriangularFrameEigenScalarStatement
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupAction
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameGam
open ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Semi Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ}

theorem GlobalTheory.FrameGam.gram_frPt [SmoothOfRelativeDimension Dw.dim (genStr Z)] (x : OddPrimesWithRootsOfUnity Z) (y y' : FrPt Xo c (CAt σ))
    (e : y.x = y'.x) (τ : E →+* ℂ) (ρ : ℂ) (hρ : ‖ρ‖ = 1)
    (h : ∀ i, IsCombAt (S := CAt σ) y'.x (y'.u τ) (Pi.single i ρ) (y.u τ i)) :
    x.gram (cxPt Z y) (cxFrame Z y) τ = x.gram (cxPt Z y') (cxFrame Z y') τ := by sorry
