-- Prove2me | Theorems.hex_b6.hex_ef.Thm_GlobalTheory_LogU_aeval_logDefect
-- name    : GlobalTheory.LogU.aeval_logDefect
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:01:23.466726+00:00
-- url     : https://prove2.me/theorems/b6ef339a-09df-4153-9187-b93834adb687
-- title:
--   Log U: aeval log Defect
-- statement:
--   The Log U construction uses the aeval log Defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalLogDefect.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalLogDefect.lean#L18-L22

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogU

theorem GlobalTheory.LogU.aeval_logDefect {R : Type} [CommRing R] (n : ℕ) (a b : R) :
    MvPolynomial.aeval ![a, b] (logDefect n) = truncLogF n (a + b + a * b) - truncLogF n a - truncLogF n b := by sorry
