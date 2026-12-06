-- Prove2me | Theorems.hex_6b.hex_ac.Thm_GlobalTheory_CompanionTheory_SecInf_secInf
-- name    : GlobalTheory.CompanionTheory.SecInf.secInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:22:02.452682+00:00
-- url     : https://prove2.me/theorems/6bac9533-6087-52df-a170-584169dd0890
-- title:
--   Sec Inf: sec Inf
-- statement:
--   The Sec Inf construction uses the sec Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSection.lean#L267-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanSection.lean#L267-L300

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRealCoords
import Definitions.hex_da.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousBiadditiveBounded
import Definitions.hex_10.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnRingInverseOfIsOpenEmbeddingUnits
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_20.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecInf
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000

theorem GlobalTheory.CompanionTheory.SecInf.secInf : PositivityTheory.PfSWUS.SchInf.SecInf := by sorry
