-- Prove2me | Theorems.hex_5c.hex_ba.Thm_GlobalTheory_CompanionTheory_MixZ_Orbit_exists_mem_blockChart
-- name    : GlobalTheory.CompanionTheory.MixZ.Orbit.exists_mem_blockChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:41:28.311587+00:00
-- url     : https://prove2.me/theorems/5cbab077-f539-5295-a979-248fe26660c0
-- title:
--   Orbit: exists mem block Chart
-- statement:
--   The Orbit construction uses the exists mem block Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointsEqIffSameTorusOrbit.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointsEqIffSameTorusOrbit.lean#L20-L22

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_24.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueComplexPointUnder
import Definitions.hex_8b.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbit
import Definitions.hex_11.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbit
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
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.Orbit
variable {m : ℕ} {n : Fin (m + 1) → ℕ}

theorem GlobalTheory.CompanionTheory.MixZ.Orbit.exists_mem_blockChart (w : GlobalTheory.CxPts (mpStr ℤ m n) σ₀) (k : Fin (m + 1)) :
    ∃ i, w ∈ ptsIn (mpStr ℤ m n) σ₀ (blockChart n k i) := by sorry
