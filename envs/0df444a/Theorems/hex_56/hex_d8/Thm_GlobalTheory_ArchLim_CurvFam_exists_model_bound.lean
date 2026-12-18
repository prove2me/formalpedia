-- Prove2me | Theorems.hex_56.hex_d8.Thm_GlobalTheory_ArchLim_CurvFam_exists_model_bound
-- name    : GlobalTheory.ArchLim.CurvFam.exists_model_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:33.010561+00:00
-- url     : https://prove2.me/theorems/56d810c7-c3ae-525a-a4ac-16aef6f495bc
-- title:
--   Curv Fam: exists model bound
-- statement:
--   The Curv Fam construction uses the exists model bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L284-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingOfPositivePotential.lean#L284-L370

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
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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

theorem GlobalTheory.ArchLim.CurvFam.exists_model_bound (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) [CompactSpace (CxPts (genStr s.T.Z) σ)]
    {α : LocPot (CxPts (genStr s.T.Z) σ)} {Λ : Fin x.m → LocPot (CxPts (genStr s.T.Z) σ)}
    {sg : Fin x.m → CxPts (genStr s.T.Z) σ → CxPts (genStr s.T.Z) σ → ℂ} {t Cg Cm ρ₁ : ℝ}
    (hB : IsBoundary (manifold s.T.Z σ).finAtlas Λ sg fun i => {y | LiesIn y (x.cpt i)})
    (hn : ∀ i y, normSec (Λ i) (sg i) y = x.nrm σ i y) (hS : ScalarBounds Λ sg fun i => {y | LiesIn y (x.cpt i)})
    (hCg : 0 < Cg) (hG : GrowthBounds (manifold s.T.Z σ).finAtlas α Λ sg (fun i => {y | LiesIn y (x.cpt i)}) t Cg)
    {ψ : OpenPartialHomeomorph (CxPts (genStr s.T.Z) σ) (Fin S.Dw.dim → ℂ)} {σ' : Fin x.m → Option (Fin S.Dw.dim)}
    (hψ : IsAdaptedPolydisc (manifold s.T.Z σ).finAtlas (fun i => {y | LiesIn y (x.cpt i)}) ψ σ') (hρ₁ : 0 < ρ₁)
    (hρ₁1 : ρ₁ ≤ 1) (hfm : ∀ z ∈ Metric.ball (0 : Fin S.Dw.dim → ℂ) ρ₁, ψ.symm z ∉ ⋃ i, {y | LiesIn y (x.cpt i)} →
      ∀ w, formAt ψ (poincarePot α Λ sg t) z w ≤ Cm * modelAt σ' z w)
    {g : ∀ y : CxPts (genStr s.T.Z) σ, EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)}
    (hHol : HolFam (Metric.ball 0 ρ₁) fun z => ⟨ψ.symm z, g (ψ.symm z)⟩)
    (hsm : ∀ τ, IsPosFrame (Metric.ball 0 ρ₁) fun z => ((x.eigMet σ).gram (ψ.symm z) (g (ψ.symm z)) τ)ᵀ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ τ, ∀ z ∈ Metric.ball (0 : Fin S.Dw.dim → ℂ) ρ, Inner (ψ.symm z) →
      MContDiffAt 2 (fun v => ((x.eigMetAt σ (some R)).gram (ψ.symm v) (g (ψ.symm v)) τ)ᵀ) z ∧ ∀ ξ η,
        opNorm ((x.eigMetAt σ (some R)).gram (ψ.symm z) (g (ψ.symm z)) τ)ᵀ
          ((x.eigMetAt σ (some R)).gram (ψ.symm z) (g (ψ.symm z)) τ)ᵀ
          (curv (fun v => ((x.eigMetAt σ (some R)).gram (ψ.symm v) (g (ψ.symm v)) τ)ᵀ) z ξ η) ≤
          C * √(modelAt σ' z ξ) * √(modelAt σ' z η) := by sorry
