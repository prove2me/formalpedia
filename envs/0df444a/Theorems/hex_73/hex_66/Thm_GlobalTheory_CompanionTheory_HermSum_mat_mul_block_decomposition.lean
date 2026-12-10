-- Prove2me | Theorems.hex_73.hex_66.Thm_GlobalTheory_CompanionTheory_HermSum_mat_mul_block_decomposition
-- name    : GlobalTheory.CompanionTheory.HermSum.mat_mul_block_decomposition
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:41:45.914115+00:00
-- url     : https://prove2.me/theorems/73669b8e-29f1-554a-8a64-2fcd052f1467
-- title:
--   Herm Sum: mat mul block decomposition
-- statement:
--   The Herm Sum construction uses the mat mul block decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightPowerSummableRationalHermitian.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightPowerSummableRationalHermitian.lean#L20-L20

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionLeftInvariantRationalParabolic
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarPartIdentity
import Definitions.hex_17.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerSummableRationalHermitian
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_StdUnn_Frame_block_matrix_one
import Theorems.hex_ff.hex_49.Thm_GlobalTheory_StdUnn_Frame_submatrix_fromBlocks_mul
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_StdUnn_Model_block_matrix_one
import Theorems.hex_56.hex_51.Thm_GlobalTheory_StdUnn_Model_submatrix_fromBlocks_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HermSum
open GlobalTheory.StdUnn.Model (submatrix_fromBlocks_mul block_matrix_one)

theorem GlobalTheory.CompanionTheory.HermSum.mat_mul_block_decomposition {D : D7} {n : ℕ} (g h : G D n) : mat (g * h) = mat g * mat h := by sorry
