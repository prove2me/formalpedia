-- Prove2me | Theorems.hex_78.hex_8e.Thm_GlobalTheory_T_linear_independent_complex_map
-- name    : GlobalTheory.T.linear_independent_complex_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:46:33.063888+00:00
-- url     : https://prove2.me/theorems/788e2d8c-1bdb-490e-bf8b-6431aac309d8
-- title:
--   T: linear independent complex map
-- statement:
--   The T construction uses the linear independent complex map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentComplexMapStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearIndependentComplexMapStatement.lean#L6-L7

import Mathlib
import Definitions.hex_82.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMap
import Mathlib
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linear_independent_complex_map : ∀ {E : Type} [Field E] {r n : ℕ} (τ : E →+* ℂ) (e : Fin n → Matrix (Fin r) (Fin r) E), LinearIndependent E e → LinearIndependent ℝ (fun i => (e i).map τ) := by sorry
