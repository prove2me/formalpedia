-- Prove2me | Theorems.hex_bd.hex_4e.Thm_GlobalTheory_T_acris_series_terms_mem_prime_pow
-- name    : GlobalTheory.T.acris_series_terms_mem_prime_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:23:20.247492+00:00
-- url     : https://prove2.me/theorems/bd4e0695-6fe0-5a87-9455-6fa4c15343e0
-- title:
--   T: acris series terms mem prime pow
-- statement:
--   The T construction uses the acris series terms mem prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_58.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePow
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_d3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acris_series_terms_mem_prime_pow : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (x : Fl l), 2 ≤ h → ‖sh x‖ ≤ ‖(l : ℂ_[l])‖ → ∃ c : ℤ → Acris l, (∀ n : ℤ, (l : Acris l) ^ n.natAbs ∣ c n) ∧ ∀ n : ℤ, (l : Acris l) ^ n.toNat * c n = (l : Acris l) ^ (-n).toNat * algebraMap (Ainf l) (Acris l) (tm (pw (n * h) x)) := by sorry
