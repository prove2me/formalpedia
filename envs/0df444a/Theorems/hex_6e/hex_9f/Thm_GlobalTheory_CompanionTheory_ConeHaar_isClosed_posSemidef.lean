-- Prove2me | Theorems.hex_6e.hex_9f.Thm_GlobalTheory_CompanionTheory_ConeHaar_isClosed_posSemidef
-- name    : GlobalTheory.CompanionTheory.ConeHaar.isClosed_posSemidef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:52:36.55402+00:00
-- url     : https://prove2.me/theorems/6e9fd5c9-eff4-5fb1-9060-8d7664d0462c
-- title:
--   Cone Haar: is Closed pos Semidef
-- statement:
--   The Cone Haar construction uses the is Closed pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureDensityFormula.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeMeasureDensityFormula.lean#L17-L27

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_ff.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeasureDensityFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar

theorem GlobalTheory.CompanionTheory.ConeHaar.isClosed_posSemidef (n : ℕ) : IsClosed {M : Mat n | M.PosSemidef} := by sorry
