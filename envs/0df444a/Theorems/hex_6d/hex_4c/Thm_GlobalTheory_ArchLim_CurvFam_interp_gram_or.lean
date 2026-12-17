-- Prove2me | Theorems.hex_6d.hex_4c.Thm_GlobalTheory_ArchLim_CurvFam_interp_gram_or
-- name    : GlobalTheory.ArchLim.CurvFam.interp_gram_or
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:53:31.013382+00:00
-- url     : https://prove2.me/theorems/6d4c9995-efce-5b71-b6b5-cdc0ed08cf04
-- title:
--   Curv Fam: interp gram or
-- statement:
--   The Curv Fam construction uses the interp gram or property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L267-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L267-L282

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open CategoryTheory AlgebraicGeometry Filter Topology Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CxPts GlobalTheory.HermFrame GlobalTheory.CurvInterp GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms GlobalTheory.GradedNorm
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.ArchLim.CurvFam.interp_gram_or (x : ToroidalCompactificationData s) {σ : κ.c.F →+* ℂ} (τ : D.host.E →+* ℂ) :
    (∀ (R : ℝ) (y : CxPts (genStr s.T.Z) σ) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)),
      ((x.eigMetAt σ (some R)).gram y g τ)ᵀ = ((1 - x.wt σ R y : ℝ) : ℂ) • ((x.eigMet σ).gram y g τ)ᵀ +
        (x.wt σ R y : ℂ) • ((x.hodge σ).gram y g τ)ᵀ) ∨
    ∀ (R : ℝ) (y : CxPts (genStr s.T.Z) σ) (g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)),
      ((x.eigMetAt σ (some R)).gram y g τ)ᵀ = dualRev (((1 - x.wt σ R y : ℝ) : ℂ) • dualRev ((x.eigMet σ).gram y g τ)ᵀ +
        (x.wt σ R y : ℂ) • dualRev ((x.hodge σ).gram y g τ)ᵀ) := by sorry
