-- Prove2me | Theorems.hex_8a.hex_3f.Thm_GlobalTheory_NormSurjMod_normOnto_finset_inf
-- name    : GlobalTheory.NormSurjMod.normOnto_finset_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:06.594416+00:00
-- url     : https://prove2.me/theorems/8a3f1827-3912-48cd-96af-2dbec7957ab9
-- title:
--   Norm Surj Mod: norm Onto finset inf
-- statement:
--   The Norm Surj Mod construction uses the norm Onto finset inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L142-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L142-L192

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

theorem GlobalTheory.NormSurjMod.normOnto_finset_inf (σ : R →+* R) (hσ : ∀ a, σ (σ a) = a) (s : Finset (Ideal R))
    (hmax : ∀ P ∈ s, P.IsMaximal) (h : ∀ P ∈ s, NormOnto σ (P ⊓ P.comap σ)) :
    NormOnto σ (s.inf fun P => P ⊓ P.comap σ) := by sorry
