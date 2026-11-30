-- Prove2me | Theorems.hex_5e.hex_9b.Thm_GlobalTheory_CompanionTheory_ConeHaar_Fin_coneW_pos
-- name    : GlobalTheory.CompanionTheory.ConeHaar.Fin.coneW_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:43:56.45685+00:00
-- url     : https://prove2.me/theorems/5e9bfa09-fdea-56d0-b6ea-12d2439c6aaa
-- title:
--   Fin: cone W pos
-- statement:
--   The Fin construction uses the cone W pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureLocallyFinite.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureLocallyFinite.lean#L59-L62

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_31.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositiveConeIsOpenStatement
import Definitions.hex_73.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Fin
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeHaar.Fin.coneW_pos {v : Fin n × Fin n → ℝ} (hv : v ∈ cone n) : coneW n v ≠ 0 := by sorry
