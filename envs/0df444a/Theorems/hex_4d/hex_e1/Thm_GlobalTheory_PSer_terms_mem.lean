-- Prove2me | Theorems.hex_4d.hex_e1.Thm_GlobalTheory_PSer_terms_mem
-- name    : GlobalTheory.PSer.terms_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:22:07.949583+00:00
-- url     : https://prove2.me/theorems/4de12b75-10b6-5e58-8c14-9ca3390538f4
-- title:
--   PSer: terms mem
-- statement:
--   The PSer construction uses the terms mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePow.lean#L26-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisSeriesTermsMemPrimePow.lean#L26-L72

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_0f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TmPowDvd
import Definitions.hex_58.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisSeriesTermsMemPrimePow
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
open GlobalTheory GlobalTheory.PSer

theorem GlobalTheory.PSer.terms_mem (l : ℕ) [Fact l.Prime] (h : ℕ) (x : Fl l) (hh : 2 ≤ h)
    (hx : ‖sh x‖ ≤ ‖(l : ℂ_[l])‖) :
    ∃ c : ℤ → Acris l, (∀ n : ℤ, (l : Acris l) ^ n.natAbs ∣ c n) ∧ ∀ n : ℤ,
      (l : Acris l) ^ n.toNat * c n =
        (l : Acris l) ^ (-n).toNat * algebraMap (Ainf l) (Acris l) (tm (pw (n * h) x)) := by sorry
