-- Prove2me | Theorems.hex_84.hex_c6.Thm_GlobalTheory_NormSurjMod_comap_comap_invol
-- name    : GlobalTheory.NormSurjMod.comap_comap_invol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:10.188619+00:00
-- url     : https://prove2.me/theorems/84c68be2-f7e4-4e27-82c2-3bfa0c368b68
-- title:
--   Norm Surj Mod: comap comap invol
-- statement:
--   The Norm Surj Mod construction uses the comap comap invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L137-L140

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

theorem GlobalTheory.NormSurjMod.comap_comap_invol (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (P : Ideal R) :
    (P.comap σ).comap σ = P := by sorry
