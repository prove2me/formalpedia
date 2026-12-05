-- Prove2me | Theorems.hex_94.hex_12.Thm_GlobalTheory_T_tiltUntilt_multiplicative_extension_surjective
-- name    : GlobalTheory.T.tiltUntilt_multiplicative_extension_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:35:48.623886+00:00
-- url     : https://prove2.me/theorems/94120efc-930e-5c63-8551-9bdb80b8bcfa
-- title:
--   T: tilt Untilt multiplicative extension surjective
-- statement:
--   The T construction uses the tilt Untilt multiplicative extension surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltMultiplicativeExtensionSurjectiveStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltMultiplicativeExtensionSurjectiveStatement.lean#L7-L10

import Mathlib
import Definitions.hex_88.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjective
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjectiveStatement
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

theorem GlobalTheory.T.tiltUntilt_multiplicative_extension_surjective : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] (ι : Fl l →+* F) (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ t : ℂ_[l], ∃ z : F, tsh z = t := by sorry
