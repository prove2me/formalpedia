-- Prove2me | Theorems.hex_4a.hex_8f.Thm_GlobalTheory_T_norm_tiltUntilt_le_of_frobeniusSeries_size_le
-- name    : GlobalTheory.T.norm_tiltUntilt_le_of_frobeniusSeries_size_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:30.258309+00:00
-- url     : https://prove2.me/theorems/4a8fbab0-ba85-5dee-a45f-33eb08693876
-- title:
--   T: norm tilt Untilt le of frobenius Series size le
-- statement:
--   The T construction uses the norm tilt Untilt le of frobenius Series size le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTiltUntiltLeOfFrobeniusSeriesSizeLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormTiltUntiltLeOfFrobeniusSeriesSizeLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_68.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLe
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_73.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTiltUntiltLeOfFrobeniusSeriesSizeLeStatement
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

theorem GlobalTheory.T.norm_tiltUntilt_le_of_frobeniusSeries_size_le : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (ρ : ℝ) (x : Fl l), 2 ≤ h → 0 ≤ ρ → ρ < 1 → ‖sh x‖ < 1 → (∀ j : ℕ, j < 2 → ‖lam h j x‖ ≤ gam l h j ρ) → ‖sh x‖ ≤ ρ := by sorry
