-- Prove2me | Theorems.hex_cd.hex_f6.Thm_GlobalTheory_CompanionTheory_RSEuler_mulExt_mul
-- name    : GlobalTheory.CompanionTheory.RSEuler.mulExt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:10.976496+00:00
-- url     : https://prove2.me/theorems/cdf60f8b-a207-5f69-b978-5d70882f7860
-- title:
--   RSEuler: mul Ext mul
-- statement:
--   The RSEuler construction uses the mul Ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinBasicFirst.lean#L14-L23

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset

theorem GlobalTheory.CompanionTheory.RSEuler.mulExt_mul (h : ℕ → ℕ → ℂ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    mulExt h (m * n) = mulExt h m * mulExt h n := by sorry
