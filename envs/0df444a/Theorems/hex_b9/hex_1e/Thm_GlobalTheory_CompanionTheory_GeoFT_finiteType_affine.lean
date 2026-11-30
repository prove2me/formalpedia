-- Prove2me | Theorems.hex_b9.hex_1e.Thm_GlobalTheory_CompanionTheory_GeoFT_finiteType_affine
-- name    : GlobalTheory.CompanionTheory.GeoFT.finiteType_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:40.565605+00:00
-- url     : https://prove2.me/theorems/b91e952f-3c1e-4ed4-8be5-56bbc67bacae
-- title:
--   Geo FT: finite Type affine
-- statement:
--   The Geo FT construction uses the finite Type affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineOpenFiniteType.lean#L9-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineOpenFiniteType.lean#L9-L23

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_4a.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoFT

theorem GlobalTheory.CompanionTheory.GeoFT.finiteType_affine {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType q] {W : X.Opens} (hW : IsAffineOpen W) :
    letI := (strV q W).toAlgebra; Algebra.FiniteType K Γ(X, W) := by sorry
