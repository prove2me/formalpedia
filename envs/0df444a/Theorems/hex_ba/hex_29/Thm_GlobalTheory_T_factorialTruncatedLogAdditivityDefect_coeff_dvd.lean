-- Prove2me | Theorems.hex_ba.hex_29.Thm_GlobalTheory_T_factorialTruncatedLogAdditivityDefect_coeff_dvd
-- name    : GlobalTheory.T.factorialTruncatedLogAdditivityDefect_coeff_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:13.732014+00:00
-- url     : https://prove2.me/theorems/ba29c351-5123-43d9-aaf4-4000c8698173
-- title:
--   T: factorial Truncated Log Additivity Defect coeff dvd
-- statement:
--   The T construction uses the factorial Truncated Log Additivity Defect coeff dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FactorialTruncatedLogAdditivityDefectCoeffDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvd
import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_e3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialTruncatedLogAdditivityDefectCoeffDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.factorialTruncatedLogAdditivityDefect_coeff_dvd : ∀ (n i j : ℕ), n ≤ i + j → ∃ d : ℤ, ((i.factorial * j.factorial : ℕ) : ℤ) * MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (GlobalTheory.LogU.logDefect n) = ((n.factorial * ((n - 1) / 2).factorial : ℕ) : ℤ) * d := by sorry
