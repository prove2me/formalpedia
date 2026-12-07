-- Prove2me | Theorems.hex_b2.hex_6d.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_finiteType_of_isAffineOpen
-- name    : GlobalTheory.CompanionTheory.MixZ.ArchEq.finiteType_of_isAffineOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:57.880551+00:00
-- url     : https://prove2.me/theorems/b26d3722-6a28-5922-8c01-37b3c24aacb2
-- title:
--   Arch Eq: finite Type of is Affine Open
-- statement:
--   The Arch Eq construction uses the finite Type of is Affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexPointsSecondCountable.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ComplexPointsSecondCountable.lean#L41-L48

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_a2.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointsSecondCountable
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq
open Topology
open scoped CommRingCat.HomTopology

theorem GlobalTheory.CompanionTheory.MixZ.ArchEq.finiteType_of_isAffineOpen {X : Scheme.{0}} (p : X ⟶ Sp ℤ) [LocallyOfFiniteType p] {U : X.Opens}
    (hU : IsAffineOpen U) : Algebra.FiniteType ℤ Γ(X, U) := by sorry
