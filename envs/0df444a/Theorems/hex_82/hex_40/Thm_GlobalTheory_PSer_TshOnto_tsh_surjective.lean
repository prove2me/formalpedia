-- Prove2me | Theorems.hex_82.hex_40.Thm_GlobalTheory_PSer_TshOnto_tsh_surjective
-- name    : GlobalTheory.PSer.TshOnto.tsh_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:28:03.476832+00:00
-- url     : https://prove2.me/theorems/8240e90c-a927-5937-b75c-d3d756c1aa5a
-- title:
--   Tsh Onto: tsh surjective
-- statement:
--   The Tsh Onto construction uses the tsh surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltMultiplicativeExtensionSurjective.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltUntiltMultiplicativeExtensionSurjective.lean#L9-L22

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLaws
import Definitions.hex_88.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjective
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
open GlobalTheory GlobalTheory.PSer GlobalTheory.PSer.TshOnto

theorem GlobalTheory.PSer.TshOnto.tsh_surjective : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] (ι : Fl l →+* F) (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ t : ℂ_[l], ∃ z : F, tsh z = t := by sorry
