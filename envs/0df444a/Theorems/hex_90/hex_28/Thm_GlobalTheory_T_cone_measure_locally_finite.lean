-- Prove2me | Theorems.hex_90.hex_28.Thm_GlobalTheory_T_cone_measure_locally_finite
-- name    : GlobalTheory.T.cone_measure_locally_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:52:41.358135+00:00
-- url     : https://prove2.me/theorems/90282a22-a8fc-5ad6-b73e-6a2afb27f99e
-- title:
--   T: cone measure locally finite
-- statement:
--   The T construction uses the cone measure locally finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureLocallyFiniteStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureLocallyFiniteStatement.lean#L13-L14

import Mathlib
import Definitions.hex_73.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFinite
import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_c7.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureLocallyFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_measure_locally_finite : ∀ n : ℕ, coneMeas n ≠ 0 ∧ ∀ C : Set (Fin n × Fin n → ℝ), IsCompact C → C ⊆ PositivityTheory.RgBcC.cone n → coneMeas n C < ⊤ := by sorry
