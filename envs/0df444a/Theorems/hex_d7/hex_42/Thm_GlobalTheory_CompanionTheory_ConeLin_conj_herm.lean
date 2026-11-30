-- Prove2me | Theorems.hex_d7.hex_42.Thm_GlobalTheory_CompanionTheory_ConeLin_conj_herm
-- name    : GlobalTheory.CompanionTheory.ConeLin.conj_herm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:44:06.365479+00:00
-- url     : https://prove2.me/theorems/d742f29f-48c5-55b2-b8ab-d237d83f5c24
-- title:
--   Cone Lin: conj herm
-- statement:
--   The Cone Lin construction uses the conj herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceActionDeterminant.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceActionDeterminant.lean#L49-L50

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
import Definitions.hex_9d.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTwistHomotopyKernel
import Definitions.hex_fc.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminant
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
open scoped ContDiff ENNReal ComplexOrder Pointwise Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLin
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeLin.conj_herm (g P : Mat n) (hP : Pᴴ = P) : (g * P * gᴴ)ᴴ = g * P * gᴴ := by sorry
