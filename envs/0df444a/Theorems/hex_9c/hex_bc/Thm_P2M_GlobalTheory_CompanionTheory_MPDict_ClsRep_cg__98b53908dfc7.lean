-- Prove2me | Theorems.hex_9c.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_MPDict_ClsRep_cg__98b53908dfc7
-- name    : P2M_GlobalTheory_CompanionTheory_MPDict_ClsRep_cg__98b53908dfc7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:50:16.96968+00:00
-- url     : https://prove2.me/theorems/9cbcd298-2aca-51af-8018-5387163a66b1
-- title:
--   P2 M Global Theory Companion Theory MPDict Cls Rep cg  98b53908dfc7: P2 M Global Theory Companion Theory MPDict Cls Rep cg  98b53908dfc7
-- statement:
--   The P2 M Global Theory Companion Theory MPDict Cls Rep cg  98b53908dfc7 construction uses the P2 M Global Theory Companion Theory MPDict Cls Rep cg  98b53908dfc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepClassDecomposition.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepClassDecomposition.lean#L57-L62

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_3a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepOfIsometric
import Definitions.hex_65.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepTensorProduct
import Definitions.hex_0b.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianO1PullbackFubiniStudyMetric
import Definitions.hex_ff.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoheightEqOneOfDimClosure
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_64.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepClassDecomposition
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
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsRelevant IsMultiProjPrime divSupp multAt geoNum charOf)
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ GlobalTheory GlobalTheory.ProjBlowup
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.ClsRep
open GlobalTheory.CompanionTheory.MPDict.IsomT GlobalTheory.CompanionTheory.MPDict.TensRep
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem P2M_GlobalTheory_CompanionTheory_MPDict_ClsRep_cg__98b53908dfc7 {G : Type*} [CommGroup G] {x x' y y' g g' : G} (h : x' = g' * x) (h' : y' = g * y) :
    x * y⁻¹ = g * g'⁻¹ * (x' * y'⁻¹) := by sorry

alias «GlobalTheory».«CompanionTheory».«MPDict».«ClsRep».«cg₄» := P2M_GlobalTheory_CompanionTheory_MPDict_ClsRep_cg__98b53908dfc7
