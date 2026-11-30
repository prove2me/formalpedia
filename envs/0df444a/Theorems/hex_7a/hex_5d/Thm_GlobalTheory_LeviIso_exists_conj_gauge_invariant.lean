-- Prove2me | Theorems.hex_7a.hex_5d.Thm_GlobalTheory_LeviIso_exists_conj_gauge_invariant
-- name    : GlobalTheory.LeviIso.exists_conj_gauge_invariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:51:04.491274+00:00
-- url     : https://prove2.me/theorems/7a5d9732-e805-5e07-b6dd-c3a32e8408c3
-- title:
--   Levi Iso: exists conj gauge invariant
-- statement:
--   The Levi Iso construction uses the exists conj gauge invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjGaugeInvariant.lean#L81-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjGaugeInvariant.lean#L81-L99

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_fa.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjGaugeInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.exists_conj_gauge_invariant : ∀ (n : ℕ) (ε : Fin n → Bool) (τ : ℂ →+* ℂ), (τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) → ∃ C : Formalism.REAL.UJ ε ≃ₜ* Formalism.REAL.UJ ε, (∀ g, uMat (C g) = (uMat g).map τ) ∧ ∀ (s : Formalism.REAL.UJ ε) (c : ℝ), IsGauge ε c → (ENNReal.ofReal c • Formalism.REAL.muG ε).map (fun g => s * C g * s⁻¹) = ENNReal.ofReal c • Formalism.REAL.muG ε := by sorry
