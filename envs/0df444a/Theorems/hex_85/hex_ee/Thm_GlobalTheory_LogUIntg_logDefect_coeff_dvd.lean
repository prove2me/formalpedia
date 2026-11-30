-- Prove2me | Theorems.hex_85.hex_ee.Thm_GlobalTheory_LogUIntg_logDefect_coeff_dvd
-- name    : GlobalTheory.LogUIntg.logDefect_coeff_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:31.018828+00:00
-- url     : https://prove2.me/theorems/85ee78b1-a8ea-4730-8dd3-5e68212e7ce0
-- title:
--   Log UIntg: log Defect coeff dvd
-- statement:
--   The Log UIntg construction uses the log Defect coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvd.lean#L146-L151

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU MvPolynomial Finset
open GlobalTheory GlobalTheory.LogUIntg

theorem GlobalTheory.LogUIntg.logDefect_coeff_dvd : ∀ (n i j : ℕ), n ≤ i + j → ∃ d : ℤ,
    ((i.factorial * j.factorial : ℕ) : ℤ) *
        MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (GlobalTheory.LogU.logDefect n) =
      ((n.factorial * ((n - 1) / 2).factorial : ℕ) : ℤ) * d := by sorry
