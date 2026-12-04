-- Prove2me | Theorems.hex_63.hex_b7.Thm_GlobalTheory_CompanionTheory_KerZeroPf_main
-- name    : GlobalTheory.CompanionTheory.KerZeroPf.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:04.628357+00:00
-- url     : https://prove2.me/theorems/63b7e766-7d6a-5d55-bfb2-c69a4c9c9bce
-- title:
--   Ker Zero Pf: main
-- statement:
--   The Ker Zero Pf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsBisMore.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImportsBisMore.lean#L14-L29

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_5f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisMore
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_48.hex_b9.Thm_GlobalTheory_CompanionTheory_KerUniq_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerZeroPf
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC

theorem GlobalTheory.CompanionTheory.KerZeroPf.main : PositivityTheory.RgBcC.KerZero := by sorry
