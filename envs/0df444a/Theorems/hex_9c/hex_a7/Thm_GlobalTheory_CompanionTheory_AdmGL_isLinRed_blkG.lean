-- Prove2me | Theorems.hex_9c.hex_a7.Thm_GlobalTheory_CompanionTheory_AdmGL_isLinRed_blkG
-- name    : GlobalTheory.CompanionTheory.AdmGL.isLinRed_blkG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:05.974766+00:00
-- url     : https://prove2.me/theorems/9ca7e615-6212-56f5-9f01-1d52c0e9f538
-- title:
--   Adm GL: is Lin Red blk G
-- statement:
--   The Adm GL construction uses the is Lin Red blk G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSetOfDetLineEqZero.lean#L72-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSetOfDetLineEqZero.lean#L72-L88

import Mathlib
import Definitions.hex_b7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlkConjTranspose
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_ff.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSetOfDetLineEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmGL
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a n : ℕ}

theorem GlobalTheory.CompanionTheory.AdmGL.isLinRed_blkG (e : Fin a × ι ≃ Fin n) : GlobalTheory.LinRed.IsLinRed (blkG e) := by sorry
