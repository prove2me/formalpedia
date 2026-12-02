-- Prove2me | Theorems.hex_a6.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:27:21.244551+00:00
-- url     : https://prove2.me/theorems/a68a93f4-b032-4e26-a5d0-c98a9936474b
-- title:
--   P2 M Global Theory Companion Theory Ar Tie Primes mem coord iff  d549ddcdeb0d: P2 M Global Theory Companion Theory Ar Tie Primes mem coord iff  d549ddcdeb0d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Tie Primes mem coord iff  d549ddcdeb0d construction uses the P2 M Global Theory Companion Theory Ar Tie Primes mem coord iff  d549ddcdeb0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecializesOfUnits.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SpecializesOfUnits.lean#L164-L166

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]

theorem P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d (y : (Σ k, J k) → Ω) {g : MRing J} {d : K → ℕ} (hg : IsMultiHomog g d) :
    g ∈ mCoordIdeal y ↔ eval₂ (Int.castRingHom Ω) y g = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«TiePrimes».«mem_coord_iff'» := P2M_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff__d549ddcdeb0d
