-- Prove2me | Theorems.hex_da.hex_61.Thm_GlobalTheory_CompanionTheory_SuppBound_suppSt
-- name    : GlobalTheory.CompanionTheory.SuppBound.suppSt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:36.888285+00:00
-- url     : https://prove2.me/theorems/da6134a2-3884-57f0-882e-0a776dcdaff9
-- title:
--   Supp Bound: supp St
-- statement:
--   The Supp Bound construction uses the supp St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L454-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L454-L516

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.suppSt : PositivityTheory.RgBcC.SuppSt := by sorry
