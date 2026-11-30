-- Prove2me | Theorems.hex_cc.hex_0e.Thm_GlobalTheory_DiffBaseChange_map_different_le_sup
-- name    : GlobalTheory.DiffBaseChange.map_different_le_sup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:02:49.627131+00:00
-- url     : https://prove2.me/theorems/cc0ee1d9-dff1-4a7d-8991-33f83df29aef
-- title:
--   Diff Base Change: map different le sup
-- statement:
--   The Diff Base Change construction uses the map different le sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MapDifferentLeDifferentSupIntermediateField.lean#L112-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MapDifferentLeDifferentSupIntermediateField.lean#L112-L129

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_6a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MapDifferentLeDifferentSupIntermediateField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.DiffBaseChange

theorem GlobalTheory.DiffBaseChange.map_different_le_sup (F F' : IntermediateField ℚ ℂ) [NumberField F] [NumberField F'] [NumberField ↥(F ⊔ F')] :
    letI : Algebra F ↥(F ⊔ F') := (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
    (differentIdeal ℤ (𝓞 F')).map
      (RingOfIntegers.mapRingHom (IntermediateField.inclusion (le_sup_right : F' ≤ F ⊔ F')).toRingHom) ≤
      differentIdeal (𝓞 F) (𝓞 ↥(F ⊔ F')) := by sorry
