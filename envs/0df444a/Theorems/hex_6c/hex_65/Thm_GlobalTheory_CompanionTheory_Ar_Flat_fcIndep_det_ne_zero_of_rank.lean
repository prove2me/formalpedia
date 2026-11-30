-- Prove2me | Theorems.hex_6c.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_fcIndep_det_ne_zero_of_rank
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.fcIndep_det_ne_zero_of_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:46:18.770474+00:00
-- url     : https://prove2.me/theorems/6c65992b-fe32-4b26-8de6-c52ebc41c076
-- title:
--   Flat: fc Indep det ne zero of rank
-- statement:
--   The Flat construction uses the fc Indep det ne zero of rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FcIndepDetNeZeroOfRank.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FcIndepDetNeZeroOfRank.lean#L6-L13

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.fcIndep_det_ne_zero_of_rank {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (h : B.rank = n) :
    B.det ≠ 0 := by sorry
