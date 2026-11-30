-- Prove2me | Theorems.hex_b6.hex_7f.Thm_GlobalTheory_PrimAnnih_exists_extend
-- name    : GlobalTheory.PrimAnnih.exists_extend
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:18:44.691802+00:00
-- url     : https://prove2.me/theorems/b67f3bc0-c85f-48cb-be4c-ac72cd1c400a
-- title:
--   Prim Annih: exists extend
-- statement:
--   The Prim Annih construction uses the exists extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilator.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimitiveAnnihilator.lean#L99-L108

import Mathlib
import Definitions.hex_16.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.PrimAnnih

theorem GlobalTheory.PrimAnnih.exists_extend (F Ω : Type) [Field F] [NumberField F] [Field Ω] [CharZero Ω]
    (σ : 𝓞 F →+* Ω) : ∃ σ' : F →ₐ[ℚ] Ω, ∀ a : 𝓞 F, σ' (algebraMap (𝓞 F) F a) = σ a := by sorry
