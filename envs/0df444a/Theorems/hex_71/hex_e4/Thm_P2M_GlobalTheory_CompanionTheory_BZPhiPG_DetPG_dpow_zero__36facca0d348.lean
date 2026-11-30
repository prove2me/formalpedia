-- Prove2me | Theorems.hex_71.hex_e4.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_zero__36facca0d348
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_zero__36facca0d348
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:27:45.956699+00:00
-- url     : https://prove2.me/theorems/71e4c07a-b48e-5b54-b1b2-f60e9325cd0d
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG Det PG dpow zero  36facca0d348: P2 M Global Theory Companion Theory BZPhi PG Det PG dpow zero  36facca0d348
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG Det PG dpow zero  36facca0d348 construction uses the P2 M Global Theory Companion Theory BZPhi PG Det PG dpow zero  36facca0d348 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusCharactersProductOne.lean#L61-L63

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_f3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharactersProductOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.DetPG
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_zero__36facca0d348 (n : ℕ) : dpow (k := k) n 0 = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«DetPG».«dpow_zero'» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_DetPG_dpow_zero__36facca0d348
