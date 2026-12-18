-- Prove2me | Theorems.hex_af.hex_37.Thm_P2M_GlobalTheory_EigGramChart_form_blockDiagonal__925effa26861
-- name    : P2M_GlobalTheory_EigGramChart_form_blockDiagonal__925effa26861
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:45:31.018002+00:00
-- url     : https://prove2.me/theorems/af376a68-8ff8-589c-87aa-0207c5288ba2
-- title:
--   P2 M Global Theory Eig Gram Chart form block Diagonal  925effa26861: P2 M Global Theory Eig Gram Chart form block Diagonal  925effa26861
-- statement:
--   The P2 M Global Theory Eig Gram Chart form block Diagonal  925effa26861 construction uses the P2 M Global Theory Eig Gram Chart form block Diagonal  925effa26861 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFrameCurvatureLimit.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFrameCurvatureLimit.lean#L22-L36

import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualEigOfHasDual
import Definitions.hex_3d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFrameCurvatureLimit
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_76.hex_71.Thm_GlobalTheory_DRBaseEx_pairMat_mulVec_crd
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_SymLin_Rep_form
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigGramChart
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.DRBaseEx (pairMat pairMat_mulVec_crd)

theorem P2M_GlobalTheory_EigGramChart_form_blockDiagonal__925effa26861 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ τ, Fintype (m τ)]
    [∀ τ, DecidableEq (m τ)] (A : ∀ τ, Matrix (m τ) (m τ) ℂ) (v w : (Σ τ, m τ) → ℂ) :
    form (blockDiagonal' A) v w = ∑ τ, form (A τ) (fun j => v ⟨τ, j⟩) fun j => w ⟨τ, j⟩ := by sorry

alias «GlobalTheory».«EigGramChart».«form_blockDiagonal'» := P2M_GlobalTheory_EigGramChart_form_blockDiagonal__925effa26861
