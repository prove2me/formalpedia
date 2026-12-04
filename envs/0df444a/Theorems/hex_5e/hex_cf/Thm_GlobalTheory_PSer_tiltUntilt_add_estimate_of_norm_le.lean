-- Prove2me | Theorems.hex_5e.hex_cf.Thm_GlobalTheory_PSer_tiltUntilt_add_estimate_of_norm_le
-- name    : GlobalTheory.PSer.tiltUntilt_add_estimate_of_norm_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:14.476588+00:00
-- url     : https://prove2.me/theorems/5ecf1b72-fabf-5863-8abd-6e0cf9d564b6
-- title:
--   PSer: tilt Untilt add estimate of norm le
-- statement:
--   The PSer construction uses the tilt Untilt add estimate of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltAddEstimateLe.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltAddEstimateLe.lean#L11-L25

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_69.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltInjectiveAndDvdOfNormLeStatement
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLawsStatement
import Definitions.hex_75.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltAddEstimateLe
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

theorem GlobalTheory.PSer.tiltUntilt_add_estimate_of_norm_le (l : ℕ) [Fact l.Prime] (x y : Fl l) (hxy : ‖sh x‖ ≤ ‖sh y‖) :
    ‖sh (x + y) - sh x - sh y‖ ≤ ‖(l : ℂ_[l])‖ * ‖sh y‖ ∧ ‖sh (x + y)‖ ≤ ‖sh y‖ := by sorry
