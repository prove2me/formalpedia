-- Prove2me | Theorems.hex_6f.hex_d0.Thm_GlobalTheory_T_finite_of_locally_finite_free_localizations
-- name    : GlobalTheory.T.finite_of_locally_finite_free_localizations
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:36.469452+00:00
-- url     : https://prove2.me/theorems/6fd00ed9-2566-5526-9cc5-b00629b120a4
-- title:
--   T: finite of locally finite free localizations
-- statement:
--   The T construction uses the finite of locally finite free localizations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocallyFiniteFreeLocalizationsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOfLocallyFiniteFreeLocalizationsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizations
import Mathlib
import Definitions.hex_66.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocallyFiniteFreeLocalizationsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_of_locally_finite_free_localizations : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M], (∀ q : PrimeSpectrum R, ∃ r : R, r ∉ q.asIdeal ∧ ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F) (_ : Module (Localization.Away r) F) (_ : IsScalarTower R (Localization.Away r) F) (_ : Module.Finite (Localization.Away r) F) (_ : Module.Free (Localization.Away r) F) (ϕ : M →ₗ[R] F), IsLocalizedModule (Submonoid.powers r) ϕ) → Module.Finite R M ∧ Module.Projective R M := by sorry
