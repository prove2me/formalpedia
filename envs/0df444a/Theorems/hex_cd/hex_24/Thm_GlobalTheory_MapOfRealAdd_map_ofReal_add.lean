-- Prove2me | Theorems.hex_cd.hex_24.Thm_GlobalTheory_MapOfRealAdd_map_ofReal_add
-- name    : GlobalTheory.MapOfRealAdd.map_ofReal_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:44:09.5651+00:00
-- url     : https://prove2.me/theorems/cd244f29-dad7-5637-8f26-64bcbead4efe
-- title:
--   Map Of Real Add: map of Real add
-- statement:
--   The Map Of Real Add construction uses the map of Real add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapOfRealAdd.lean#L5-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapOfRealAdd.lean#L5-L12

import Mathlib
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MapOfRealAdd

theorem GlobalTheory.MapOfRealAdd.map_ofReal_add :
    (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ :=
      @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ));
    ∀ {m n : Type} (M N : Matrix m n ℝ), d1 (M + N) = d1 M + d1 N) := by sorry
