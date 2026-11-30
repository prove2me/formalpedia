-- Prove2me | Theorems.hex_7b.hex_50.Thm_GlobalTheory_absNorm_map_ringOfIntegers_hom
-- name    : GlobalTheory.absNorm_map_ringOfIntegers_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:12:50.498281+00:00
-- url     : https://prove2.me/theorems/7b5018af-1477-481e-bb6c-d0e0f65dc8e8
-- title:
--   Global Theory: abs Norm map ring Of Integers hom
-- statement:
--   The Global Theory construction uses the abs Norm map ring Of Integers hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMapRingOfIntegersHom.lean#L6-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMapRingOfIntegersHom.lean#L6-L35

import Mathlib
import Definitions.hex_0e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMapRingOfIntegersHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.absNorm_map_ringOfIntegers_hom (E K : Type) [Field E] [NumberField E] [Field K]
    [NumberField K] (τ : 𝓞 E →+* 𝓞 K) (𝔞 : Ideal (𝓞 E)) :
    Module.finrank ℚ E ∣ Module.finrank ℚ K ∧
      Ideal.absNorm (𝔞.map τ) = Ideal.absNorm 𝔞 ^ (Module.finrank ℚ K / Module.finrank ℚ E) := by sorry
