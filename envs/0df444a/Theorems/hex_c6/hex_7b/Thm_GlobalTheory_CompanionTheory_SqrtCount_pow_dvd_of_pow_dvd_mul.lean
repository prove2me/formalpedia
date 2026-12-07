-- Prove2me | Theorems.hex_c6.hex_7b.Thm_GlobalTheory_CompanionTheory_SqrtCount_pow_dvd_of_pow_dvd_mul
-- name    : GlobalTheory.CompanionTheory.SqrtCount.pow_dvd_of_pow_dvd_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:33.430304+00:00
-- url     : https://prove2.me/theorems/c67bbe9d-854c-5265-b330-ac2a3c719887
-- title:
--   Sqrt Count: pow dvd of pow dvd mul
-- statement:
--   The Sqrt Count construction uses the pow dvd of pow dvd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L42-L66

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

theorem GlobalTheory.CompanionTheory.SqrtCount.pow_dvd_of_pow_dvd_mul {p : ℤ} (hp : Prime p) :
    ∀ (h j : ℕ) (A B : ℤ), ¬ p ^ (h + 1) ∣ A → p ^ j ∣ A * B → p ^ (j - h) ∣ B := by sorry
