-- Prove2me | Theorems.hex_b4.hex_e0.Thm_GlobalTheory_CompanionTheory_MPDict_ClsRep_cls_eq_of_isHermRep
-- name    : GlobalTheory.CompanionTheory.MPDict.ClsRep.cls_eq_of_isHermRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:52:59.623173+00:00
-- url     : https://prove2.me/theorems/b4e0ef3b-1193-503c-9761-589c8fbb96e7
-- title:
--   Cls Rep: cls eq of is Herm Rep
-- statement:
--   The Cls Rep construction uses the cls eq of is Herm Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepClassDecomposition.lean#L191-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepClassDecomposition.lean#L191-L195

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
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_c8.hex_eb.Thm_GlobalTheory_ProjBlowup_isLB_pullO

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

theorem GlobalTheory.CompanionTheory.MPDict.ClsRep.cls_eq_of_isHermRep : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)) (A : Geo.HermLine (Bk n)), IsHermRep M A → cls M.B M.isLB = ∑ k, A.a k • cls (pullO (prB n k) 1) (isLB_pullO _ 1) := by sorry
