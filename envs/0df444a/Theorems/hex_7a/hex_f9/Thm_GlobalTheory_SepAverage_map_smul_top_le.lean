-- Prove2me | Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SepAverage_map_smul_top_le
-- name    : GlobalTheory.SepAverage.map_smul_top_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:19.560699+00:00
-- url     : https://prove2.me/theorems/7af96951-90b3-4c3a-99a9-7424ee9d9d89
-- title:
--   Sep Average: map smul top le
-- statement:
--   The Sep Average construction uses the map smul top le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentSeparabilityAverage.lean#L17-L24

import Mathlib
import Definitions.hex_4c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSeparabilityAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepAverage
variable {C : Type} [CommRing C] {H : Type*} [AddCommGroup H] [Module C H]

theorem GlobalTheory.SepAverage.map_smul_top_le (I : Ideal C) (f : Module.End C H) (P : Submodule C H)
    (hf : ∀ w, f w ∈ P) : ∀ w ∈ I • (⊤ : Submodule C H), f w ∈ I • P := by sorry
