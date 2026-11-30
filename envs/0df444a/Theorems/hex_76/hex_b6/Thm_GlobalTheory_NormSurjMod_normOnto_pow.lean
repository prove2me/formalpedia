-- Prove2me | Theorems.hex_76.hex_b6.Thm_GlobalTheory_NormSurjMod_normOnto_pow
-- name    : GlobalTheory.NormSurjMod.normOnto_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:27.510082+00:00
-- url     : https://prove2.me/theorems/76b61638-d576-4769-b7fa-81ba50db223e
-- title:
--   Norm Surj Mod: norm Onto pow
-- statement:
--   The Norm Surj Mod construction uses the norm Onto pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L34-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormOntoOfLeRadical.lean#L34-L61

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

theorem GlobalTheory.NormSurjMod.normOnto_pow (σ : R →+* R) (w : R) (hσ : ∀ a, σ (σ a) = a) (hw : w + σ w = 1) (I : Ideal R)
    (hI : ∀ a ∈ I, σ a ∈ I) (h : NormOnto σ I) : ∀ m, 1 ≤ m → NormOnto σ (I ^ m) := by sorry
