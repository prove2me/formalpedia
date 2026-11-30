-- Prove2me | Theorems.hex_b0.hex_4a.Thm_GlobalTheory_FinGL_Bruhat_exists_col_reduced
-- name    : GlobalTheory.FinGL.Bruhat.exists_col_reduced
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:32.095134+00:00
-- url     : https://prove2.me/theorems/b04a41da-6353-50b0-81e9-3b85de0a95d3
-- title:
--   Bruhat: exists col reduced
-- statement:
--   The Bruhat construction uses the exists col reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L58-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsColReduced.lean#L58-L140

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Bruhat
variable {F : Type} [Field F] {n : ℕ}

theorem GlobalTheory.FinGL.Bruhat.exists_col_reduced (g : GL (Fin n) F) :
    ∃ u ∈ unip F n, ∃ σ : Equiv.Perm (Fin n),
      (∀ c, ((g * u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) (σ c) c ≠ 0) ∧
      ∀ a c, σ c < a → ((g * u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) a c = 0 := by sorry
