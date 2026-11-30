-- Prove2me | Theorems.hex_6d.hex_1f.Thm_GlobalTheory_NormSurjMod_stable_inf_comap
-- name    : GlobalTheory.NormSurjMod.stable_inf_comap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:11.61485+00:00
-- url     : https://prove2.me/theorems/6d1fc163-e3bb-47c2-be50-1c35f458f89f
-- title:
--   Norm Surj Mod: stable inf comap
-- statement:
--   The Norm Surj Mod construction uses the stable inf comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L130-L135

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSurjMod
variable {R : Type} [CommRing R]

theorem GlobalTheory.NormSurjMod.stable_inf_comap (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) :
    ∀ a ∈ P ⊓ P.comap σ, σ a ∈ P ⊓ P.comap σ := by sorry
