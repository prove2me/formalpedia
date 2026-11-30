-- Prove2me | Theorems.hex_c6.hex_c7.Thm_GlobalTheory_MapOfRealOne_map_ofReal_one
-- name    : GlobalTheory.MapOfRealOne.map_ofReal_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:44:27.693302+00:00
-- url     : https://prove2.me/theorems/c6c7f5c5-6895-4c21-a194-5f76b7fe4b96
-- title:
--   Map Of Real One: map of Real one
-- statement:
--   The Map Of Real One construction uses the map of Real one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapOfRealOne.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapOfRealOne.lean#L5-L8

import Mathlib
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MapOfRealOne

theorem GlobalTheory.MapOfRealOne.map_ofReal_one :
    (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ := @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ)); ∀ {m : Type} [inst : DecidableEq m], d1 (1 : Matrix m m ℝ) = (1 : Matrix m m ℂ)) := by sorry
