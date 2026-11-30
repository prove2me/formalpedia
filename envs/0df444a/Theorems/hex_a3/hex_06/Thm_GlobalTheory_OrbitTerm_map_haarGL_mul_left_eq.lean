-- Prove2me | Theorems.hex_a3.hex_06.Thm_GlobalTheory_OrbitTerm_map_haarGL_mul_left_eq
-- name    : GlobalTheory.OrbitTerm.map_haarGL_mul_left_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:04:22.425056+00:00
-- url     : https://prove2.me/theorems/a3064ef5-b0b8-51e7-b697-4955f13740ca
-- title:
--   Orbit Term: map haar GL mul left eq
-- statement:
--   The Orbit Term construction uses the map haar GL mul left eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapInfiniteGLHaarMeasureMulLeft.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MapInfiniteGLHaarMeasureMulLeft.lean#L9-L10

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory GlobalTheory.OrbitTerm

theorem GlobalTheory.OrbitTerm.map_haarGL_mul_left_eq : ∀ (E : Type) [Field E] [NumberField E] (j : ℕ) (γ : MatInf E j), 0 < detNorm E j γ → (haarGL E j).map (fun g => γ * g) = haarGL E j := by sorry
