-- Prove2me | Theorems.hex_75.hex_61.Thm_P2M_GlobalTheory_T_absNorm_map_ringOfIntegers_hom__ba5ec979687a
-- name    : P2M_GlobalTheory_T_absNorm_map_ringOfIntegers_hom__ba5ec979687a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:38.127077+00:00
-- url     : https://prove2.me/theorems/7561cc32-44f7-43d0-afc0-03e2552395e1
-- title:
--   P2 M Global Theory T abs Norm map ring Of Integers hom  ba5ec979687a: P2 M Global Theory T abs Norm map ring Of Integers hom  ba5ec979687a
-- statement:
--   The P2 M Global Theory T abs Norm map ring Of Integers hom  ba5ec979687a construction uses the P2 M Global Theory T abs Norm map ring Of Integers hom  ba5ec979687a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMapRingOfIntegersHomStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMapRingOfIntegersHomStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMapRingOfIntegersHom
import Mathlib
import Definitions.hex_57.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMapRingOfIntegersHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_absNorm_map_ringOfIntegers_hom__ba5ec979687a : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (τ : 𝓞 E →+* 𝓞 K) (𝔞 : Ideal (𝓞 E)), Module.finrank ℚ E ∣ Module.finrank ℚ K ∧ Ideal.absNorm (𝔞.map τ) = Ideal.absNorm 𝔞 ^ (Module.finrank ℚ K / Module.finrank ℚ E) := by sorry

alias «GlobalTheory».«T».«absNorm_map_ringOfIntegers_hom'» := P2M_GlobalTheory_T_absNorm_map_ringOfIntegers_hom__ba5ec979687a
