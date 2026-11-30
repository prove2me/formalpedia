-- Prove2me | Theorems.hex_62.hex_c0.Thm_GlobalTheory_CompanionTheory_SuppBound_real_coe_smul
-- name    : GlobalTheory.CompanionTheory.SuppBound.real_coe_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:07.346999+00:00
-- url     : https://prove2.me/theorems/62c0f61c-49cd-5eaf-aac4-93f2cf296e27
-- title:
--   Supp Bound: real coe smul
-- statement:
--   The Supp Bound construction uses the real coe smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L450-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L450-L452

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

theorem GlobalTheory.CompanionTheory.SuppBound.real_coe_smul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : (r : ℂ) • A = r • A := by sorry
