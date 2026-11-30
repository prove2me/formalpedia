-- Prove2me | Theorems.hex_6b.hex_74.Thm_GlobalTheory_linearIndependent_real_map_of_fieldEmb
-- name    : GlobalTheory.linearIndependent_real_map_of_fieldEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:47.682578+00:00
-- url     : https://prove2.me/theorems/6b744673-e45e-4f0b-b741-dcac5ba56dda
-- title:
--   Global Theory: linear Independent real map of field Emb
-- statement:
--   The Global Theory construction uses the linear Independent real map of field Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentComplexMap.lean#L6-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentComplexMap.lean#L6-L34

import Mathlib
import Definitions.hex_82.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.linearIndependent_real_map_of_fieldEmb {E : Type} [Field E] {r n : ℕ} (τ : E →+* ℂ)
    (e : Fin n → Matrix (Fin r) (Fin r) E) (he : LinearIndependent E e) :
    LinearIndependent ℝ (fun i => (e i).map τ) := by sorry
