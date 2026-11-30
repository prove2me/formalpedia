-- Prove2me | Theorems.hex_6f.hex_04.Thm_GlobalTheory_FerrandPush_upOpen_preimage
-- name    : GlobalTheory.FerrandPush.upOpen_preimage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:07.235714+00:00
-- url     : https://prove2.me/theorems/6f04a042-9af4-4ec6-bc7f-81bfe9d53945
-- title:
--   Ferrand Push: up Open preimage
-- statement:
--   The Ferrand Push construction uses the up Open preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageUpOpen.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageUpOpen.lean#L22-L26

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
open GlobalTheory GlobalTheory.FerrandPush
variable {Y₀ Y₁ : Scheme.{0}} (i : Y₀ ⟶ Y₁) [IsClosedImmersion i] [Surjective i]

theorem GlobalTheory.FerrandPush.upOpen_preimage (V : Y₁.Opens) : upOpen i (i ⁻¹ᵁ V) = V := by sorry
