-- Prove2me | Theorems.hex_8f.hex_3a.Thm_GlobalTheory_FinGL_RootExchange_mem_unip_iff
-- name    : GlobalTheory.FinGL.RootExchange.mem_unip_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:36:56.60655+00:00
-- url     : https://prove2.me/theorems/8f3aabcd-e6f8-58c8-8e4a-0595ddd269cd
-- title:
--   Root Exchange: mem unip iff
-- statement:
--   The Root Exchange construction uses the mem unip iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L198-L201

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.RootExchange.mem_unip_iff (g : GL (Fin r) F) : g ∈ unip F r ↔
    (∀ i, (g : Matrix (Fin r) (Fin r) F) i i = 1) ∧
      ∀ i j : Fin r, j.val < i.val → (g : Matrix (Fin r) (Fin r) F) i j = 0 := by sorry
