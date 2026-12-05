-- Prove2me | Theorems.hex_7f.hex_79.Thm_GlobalTheory_CompanionTheory_Polarisation_cnt_apply
-- name    : GlobalTheory.CompanionTheory.Polarisation.cnt_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:14:14.958473+00:00
-- url     : https://prove2.me/theorems/7f79497d-a252-552d-93ff-e1ee135e21d3
-- title:
--   Polarisation: cnt apply
-- statement:
--   The Polarisation construction uses the cnt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermOfCntEq.lean#L11-L13

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation
open Classical

theorem GlobalTheory.CompanionTheory.Polarisation.cnt_apply {ι : Type} {m : ℕ} (f : Fin m → ι) (i : ι) :
    cnt f i = Fintype.card {j // f j = i} := by sorry
