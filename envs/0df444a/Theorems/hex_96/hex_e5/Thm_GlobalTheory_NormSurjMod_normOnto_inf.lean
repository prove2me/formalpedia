-- Prove2me | Theorems.hex_96.hex_e5.Thm_GlobalTheory_NormSurjMod_normOnto_inf
-- name    : GlobalTheory.NormSurjMod.normOnto_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:51.730525+00:00
-- url     : https://prove2.me/theorems/96e52f5f-d133-4105-9112-68b7a970273c
-- title:
--   Norm Surj Mod: norm Onto inf
-- statement:
--   The Norm Surj Mod construction uses the norm Onto inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L11-L32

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

theorem GlobalTheory.NormSurjMod.normOnto_inf (σ : R →+* R) (I J : Ideal R) (hI : ∀ a ∈ I, σ a ∈ I) (hJ : ∀ a ∈ J, σ a ∈ J)
    (hIJ : I ⊔ J = ⊤) (h1 : NormOnto σ I) (h2 : NormOnto σ J) : NormOnto σ (I ⊓ J) := by sorry
