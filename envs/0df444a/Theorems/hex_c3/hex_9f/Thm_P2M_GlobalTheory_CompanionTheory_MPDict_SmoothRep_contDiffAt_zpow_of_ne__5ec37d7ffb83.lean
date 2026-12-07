-- Prove2me | Theorems.hex_c3.hex_9f.Thm_P2M_GlobalTheory_CompanionTheory_MPDict_SmoothRep_contDiffAt_zpow_of_ne__5ec37d7ffb83
-- name    : P2M_GlobalTheory_CompanionTheory_MPDict_SmoothRep_contDiffAt_zpow_of_ne__5ec37d7ffb83
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:22:51.531586+00:00
-- url     : https://prove2.me/theorems/c39f163a-f5ff-5d41-b699-57053e28b9bb
-- title:
--   P2 M Global Theory Companion Theory MPDict Smooth Rep cont Diff At zpow of ne  5ec37d7ffb83: P2 M Global Theory Companion Theory MPDict Smooth Rep cont Diff At zpow of ne  5ec37d7ffb83
-- statement:
--   The P2 M Global Theory Companion Theory MPDict Smooth Rep cont Diff At zpow of ne  5ec37d7ffb83 construction uses the P2 M Global Theory Companion Theory MPDict Smooth Rep cont Diff At zpow of ne  5ec37d7ffb83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepMetricSmooth.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermRepMetricSmooth.lean#L126-L131

import Mathlib
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_53.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedA
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_4a.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffineOpenAndIsPushout
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_44.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermRepMetricSmooth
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
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict
open GlobalTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.SmoothRep
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem P2M_GlobalTheory_CompanionTheory_MPDict_SmoothRep_contDiffAt_zpow_of_ne__5ec37d7ffb83 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (h0 : f x ≠ 0) (a : ℤ) : ContDiffAt ℝ ∞ (fun y => f y ^ a) x := by sorry

alias «GlobalTheory».«CompanionTheory».«MPDict».«SmoothRep».«contDiffAt_zpow_of_ne'» := P2M_GlobalTheory_CompanionTheory_MPDict_SmoothRep_contDiffAt_zpow_of_ne__5ec37d7ffb83
