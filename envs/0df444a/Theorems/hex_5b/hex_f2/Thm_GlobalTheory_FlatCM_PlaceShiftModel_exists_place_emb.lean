-- Prove2me | Theorems.hex_5b.hex_f2.Thm_GlobalTheory_FlatCM_PlaceShiftModel_exists_place_emb
-- name    : GlobalTheory.FlatCM.PlaceShiftModel.exists_place_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:13.283574+00:00
-- url     : https://prove2.me/theorems/5bf2e6e1-d3b1-529c-8d57-e4a70181a99a
-- title:
--   Place Shift Model: exists place emb
-- statement:
--   The Place Shift Model construction uses the exists place emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L61-L67

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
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
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.PlaceShiftModel
open NumberField IsDedekindDomain GlobalTheory.CompHt GlobalTheory.HTLat
variable {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]

theorem GlobalTheory.FlatCM.PlaceShiftModel.exists_place_emb (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (w : HeightOneSpectrum (𝓞 E)) (τ : E →+* ℂ_[ℓ]), ∀ a : 𝓞 E, a ∈ w.asIdeal ↔ ‖τ (a : E)‖ < 1 := by sorry
