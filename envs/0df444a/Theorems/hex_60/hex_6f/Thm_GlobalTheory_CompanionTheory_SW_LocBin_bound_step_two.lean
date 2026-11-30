-- Prove2me | Theorems.hex_60.hex_6f.Thm_GlobalTheory_CompanionTheory_SW_LocBin_bound_step_two
-- name    : GlobalTheory.CompanionTheory.SW.LocBin.bound_step_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:33.54725+00:00
-- url     : https://prove2.me/theorems/606f0df6-78c1-55ff-b7a3-051c72504fa0
-- title:
--   Loc Bin: bound step two
-- statement:
--   The Loc Bin construction uses the bound step two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMassFormula.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMassFormula.lean#L17-L41

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
import Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LocBin
open GlobalTheory.CompanionTheory.SW.GBall

theorem GlobalTheory.CompanionTheory.SW.LocBin.bound_step_two {q : ℝ} (hq : 2 ≤ q) {Dp D' : ℝ} (hD' : |D' - 1| ≤ 3 / q)
    (hDp : |Dp - 1| ≤ 1 / q ^ (2 - 1) + 1 / q ^ (2 * 2 - 1)) :
    |Dp + q ^ 2 / q ^ (2 * 2) * D' - 1| ≤ 3 / q := by sorry
