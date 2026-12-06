-- Prove2me | Theorems.hex_64.hex_e9.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Cell_sum_yPart
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.sum_yPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:17.272386+00:00
-- url     : https://prove2.me/theorems/64e9d204-2199-5aab-b9cb-674c0e4a1da1
-- title:
--   Cell: sum y Part
-- statement:
--   The Cell construction uses the sum y Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L18-L22

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_34.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCellOpenIndependent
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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell
variable {K : Type} [CommRing K] {M n : ℕ}

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.sum_yPart (X : Fin (n + 1) → Fin (M + 2) → K) (g : Fin n → K) (i : Fin M) :
    ∑ j, g j * yPart X j i = ∑ j, g j * X j.succ i.succ.succ -
      (∑ j, g j * X j.succ 0) * (Ring.inverse (X 0 0) * X 0 i.succ.succ) := by sorry
