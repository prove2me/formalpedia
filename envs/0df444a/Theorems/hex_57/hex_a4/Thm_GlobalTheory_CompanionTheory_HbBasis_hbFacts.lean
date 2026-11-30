-- Prove2me | Theorems.hex_57.hex_a4.Thm_GlobalTheory_CompanionTheory_HbBasis_hbFacts
-- name    : GlobalTheory.CompanionTheory.HbBasis.hbFacts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:30.871386+00:00
-- url     : https://prove2.me/theorems/57a44de0-f9f8-5bf3-967c-56b3289a2f6c
-- title:
--   Hb Basis: hb Facts
-- statement:
--   The Hb Basis construction uses the hb Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundFacts.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightBoundFacts.lean#L93-L95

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

theorem GlobalTheory.CompanionTheory.HbBasis.hbFacts : HbFacts := by sorry
