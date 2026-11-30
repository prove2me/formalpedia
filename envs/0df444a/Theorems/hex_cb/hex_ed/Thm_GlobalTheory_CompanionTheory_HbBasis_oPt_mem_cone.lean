-- Prove2me | Theorems.hex_cb.hex_ed.Thm_GlobalTheory_CompanionTheory_HbBasis_oPt_mem_cone
-- name    : GlobalTheory.CompanionTheory.HbBasis.oPt_mem_cone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:32.766574+00:00
-- url     : https://prove2.me/theorems/cbedc8af-17bd-5e40-be11-22b71fbc1f52
-- title:
--   Hb Basis: o Pt mem cone
-- statement:
--   The Hb Basis construction uses the o Pt mem cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundFacts.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundFacts.lean#L88-L91

import Mathlib
import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_fc.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceActionDeterminant
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HbBasis
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.LfSt
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HbBasis.oPt_mem_cone : oPt n ∈ cone n := by sorry
