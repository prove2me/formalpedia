-- Prove2me | Theorems.hex_7d.hex_95.Thm_GlobalTheory_CompanionTheory_UMod_op_one
-- name    : GlobalTheory.CompanionTheory.UMod.op_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:42:24.491621+00:00
-- url     : https://prove2.me/theorems/7d950c1c-674d-5e23-8705-bff0e26bf22d
-- title:
--   UMod: op one
-- statement:
--   The UMod construction uses the op one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L23-L25

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod

theorem GlobalTheory.CompanionTheory.UMod.op_one {d : ℕ} : op (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by sorry
