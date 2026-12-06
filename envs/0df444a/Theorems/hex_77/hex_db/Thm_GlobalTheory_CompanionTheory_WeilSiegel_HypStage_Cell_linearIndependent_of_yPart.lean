-- Prove2me | Theorems.hex_77.hex_db.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStage_Cell_linearIndependent_of_yPart
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.linearIndependent_of_yPart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:32:05.52151+00:00
-- url     : https://prove2.me/theorems/77db2f81-4641-5336-9b4f-bc549b298cbf
-- title:
--   Cell: linear Independent of y Part
-- statement:
--   The Cell construction uses the linear Independent of y Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L24-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FreeCellOpenIndependent.lean#L24-L49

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Cell.linearIndependent_of_yPart (X : Fin (n + 1) → Fin (M + 2) → K)
    (hu : IsUnit (X 0 0)) (hy : LinearIndependent K (yPart X)) : LinearIndependent K X := by sorry
