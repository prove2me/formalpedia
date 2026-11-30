-- Prove2me | Theorems.hex_7b.hex_89.Thm_GlobalTheory_KZ_SiegelModel_sl_siegel
-- name    : GlobalTheory.KZ.SiegelModel.sl_siegel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:40.987813+00:00
-- url     : https://prove2.me/theorems/7b893399-1830-4718-bcab-11c811d8bad8
-- title:
--   Siegel Model: sl siegel
-- statement:
--   The Siegel Model construction uses the sl siegel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/SiegelNeZeroIff.lean#L98-L108

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε)

theorem GlobalTheory.KZ.SiegelModel.sl_siegel {c : ℕ} {x : Fin 2 → ℚ} (γ : SL(2, ℤ))
    (hmem : T.an (siegel T c x) = ((sgC c x : ℂ → ℂ) : Mero))
    (hγ : ∀ τ : ℍ, sg c x (γ • τ) = sg c (act x γ) τ) :
    T.sl (ofSL γ) (siegel T c x) = siegel T c (act x γ) := by sorry
