-- Prove2me | Theorems.hex_4f.hex_c6.Thm_GlobalTheory_CompanionTheory_HalfIntWeight_norm_symCoeff_le
-- name    : GlobalTheory.CompanionTheory.HalfIntWeight.norm_symCoeff_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:57.458731+00:00
-- url     : https://prove2.me/theorems/4fc60e80-dc36-5d30-a9d8-a0d7ba77e998
-- title:
--   Half Int Weight: norm sym Coeff le
-- statement:
--   The Half Int Weight construction uses the norm sym Coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L30-L34

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_5f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSymCoeffLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfIntWeight.norm_symCoeff_le {r : ℂ} (hr : ‖r‖ = 1) (j : ℕ) :
    ‖symCoeff r j‖ ≤ 2 * (j : ℝ) + 1 := by sorry
