-- Prove2me | Theorems.hex_c5.hex_8b.Thm_GlobalTheory_CompanionTheory_ConeHaar_det_congr_re
-- name    : GlobalTheory.CompanionTheory.ConeHaar.det_congr_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:52.565217+00:00
-- url     : https://prove2.me/theorems/c58b0a69-2f0e-58a2-864e-f95277995ee9
-- title:
--   Cone Haar: det congr re
-- statement:
--   The Cone Haar construction uses the det congr re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureCongruenceInvariant.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureCongruenceInvariant.lean#L22-L27

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_54.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureCongruenceInvariant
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeHaar.det_congr_re (g H : Mat n) : (g * H * gᴴ).det.re = ‖g.det‖ ^ 2 * H.det.re := by sorry
