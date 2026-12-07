-- Prove2me | Theorems.hex_ab.hex_ac.Thm_GlobalTheory_CompanionTheory_SqrtCount_pow_dvd_sq_iff
-- name    : GlobalTheory.CompanionTheory.SqrtCount.pow_dvd_sq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:47.177314+00:00
-- url     : https://prove2.me/theorems/abac79f7-3036-55bf-b302-6bd9b560d1b1
-- title:
--   Sqrt Count: pow dvd sq iff
-- statement:
--   The Sqrt Count construction uses the pow dvd sq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L185-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L185-L202

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount

theorem GlobalTheory.CompanionTheory.SqrtCount.pow_dvd_sq_iff {p : ℕ} (hp : p.Prime) (j : ℕ) (a : ℤ) :
    (p : ℤ) ^ j ∣ a ^ 2 ↔ (p : ℤ) ^ ((j + 1) / 2) ∣ a := by sorry
