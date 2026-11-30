-- Prove2me | Theorems.hex_75.hex_65.Thm_GlobalTheory_FerrandPush_basicOpen_res_eq
-- name    : GlobalTheory.FerrandPush.basicOpen_res_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:00.873013+00:00
-- url     : https://prove2.me/theorems/756549d6-96bb-40bd-b45c-17d1472ce078
-- title:
--   Ferrand Push: basic Open res eq
-- statement:
--   The Ferrand Push construction uses the basic Open res eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FerrandPushoutGoodBasicOpen.lean#L8-L15

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_dc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.FerrandPush

theorem GlobalTheory.FerrandPush.basicOpen_res_eq {Y₀ Y₁ : Scheme.{0}} (i : Y₀ ⟶ Y₁) [IsClosedImmersion i] [Surjective i]
    (U : Y₀.Opens) (b : Γ(Y₁, upOpen i U)) :
    Y₀.basicOpen ((res i U).hom b) = i ⁻¹ᵁ Y₁.basicOpen b := by sorry
