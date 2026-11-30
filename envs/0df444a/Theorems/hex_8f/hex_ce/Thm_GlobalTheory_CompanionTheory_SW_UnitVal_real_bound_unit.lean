-- Prove2me | Theorems.hex_8f.hex_ce.Thm_GlobalTheory_CompanionTheory_SW_UnitVal_real_bound_unit
-- name    : GlobalTheory.CompanionTheory.SW.UnitVal.real_bound_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:42.872346+00:00
-- url     : https://prove2.me/theorems/8fce0844-e456-5475-9f2f-9c57b150aaf4
-- title:
--   Unit Val: real bound unit
-- statement:
--   The Unit Val construction uses the real bound unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityUnitLattice.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DensityUnitLattice.lean#L15-L33

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardQuadricUnit
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.UnitVal
open GlobalTheory.CompanionTheory.SW.LGPrim GlobalTheory.CompanionTheory.SW.GBall

theorem GlobalTheory.CompanionTheory.SW.UnitVal.real_bound_unit (q N : ℝ) (hq : 0 < q) (M : ℕ) (hM : 1 ≤ M)
    (h : |N - q ^ (2 * M - 1)| ≤ q ^ (M - 1)) :
    |N * (q⁻¹) ^ (2 * M - 1) - 1| ≤ 1 / q ^ M := by sorry
