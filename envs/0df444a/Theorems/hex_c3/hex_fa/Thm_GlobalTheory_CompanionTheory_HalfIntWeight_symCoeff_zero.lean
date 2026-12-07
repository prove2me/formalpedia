-- Prove2me | Theorems.hex_c3.hex_fa.Thm_GlobalTheory_CompanionTheory_HalfIntWeight_symCoeff_zero
-- name    : GlobalTheory.CompanionTheory.HalfIntWeight.symCoeff_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:53.64342+00:00
-- url     : https://prove2.me/theorems/c3fa1388-af18-58b8-8632-30c7d2570d8c
-- title:
--   Half Int Weight: sym Coeff zero
-- statement:
--   The Half Int Weight construction uses the sym Coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSymCoeffLe.lean#L13-L14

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

theorem GlobalTheory.CompanionTheory.HalfIntWeight.symCoeff_zero (r : ℂ) : symCoeff r 0 = 1 := by sorry
