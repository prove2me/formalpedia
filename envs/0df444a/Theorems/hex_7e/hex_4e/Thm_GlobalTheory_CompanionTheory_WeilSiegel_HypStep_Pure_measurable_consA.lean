-- Prove2me | Theorems.hex_7e.hex_4e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Pure_measurable_consA
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure.measurable_consA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:59.559826+00:00
-- url     : https://prove2.me/theorems/7e4e2559-bb6b-5f84-ba78-5c4850f53894
-- title:
--   Pure: measurable cons A
-- statement:
--   The Pure construction uses the measurable cons A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductMeasureCovolumeOne.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductMeasureCovolumeOne.lean#L41-L59

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_ae.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjections
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_fe.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureCovolumeOne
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure.measurable_consA {K : Type} [Zero K] [One K] [MeasurableSpace K] (M n : ℕ) :
    Measurable (fun q : (Fin n → Fin M → K) × (Fin 1 → Fin n → K) => consA q.2 q.1) := by sorry
