-- Prove2me | Theorems.hex_bb.hex_27.Thm_GlobalTheory_CompanionTheory_MixZ_VertBase_isField_of_subsingleton_primeSpectrum
-- name    : GlobalTheory.CompanionTheory.MixZ.VertBase.isField_of_subsingleton_primeSpectrum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:01:26.183645+00:00
-- url     : https://prove2.me/theorems/bb27afcd-cfc1-58b8-a151-ae16b8ace3fe
-- title:
--   Vert Base: is Field of subsingleton prime Spectrum
-- statement:
--   The Vert Base construction uses the is Field of subsingleton prime Spectrum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerCharacteristicDimensionZero.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerCharacteristicDimensionZero.lean#L20-L25

import Mathlib
import Definitions.hex_a5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPointLengthFormulaStatement
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_ff.hex_80.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CoheightEqOneOfDimClosure
import Definitions.hex_db.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLineBundleSectionsGenerateIdealSheaf
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_45.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DimOfIsArithVar
import Definitions.hex_20.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointIdealMultiprojectivePrime
import Definitions.hex_5a.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerCharacteristicDimensionZero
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.VertBase

theorem GlobalTheory.CompanionTheory.MixZ.VertBase.isField_of_subsingleton_primeSpectrum {R : Type} [CommRing R] [IsDomain R]
    (h : Subsingleton (PrimeSpectrum R)) : IsField R := by sorry
