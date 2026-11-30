-- Prove2me | Theorems.hex_6b.hex_67.Thm_GlobalTheory_FinGL_RootExchange_conj_elem_zero
-- name    : GlobalTheory.FinGL.RootExchange.conj_elem_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:36:56.26509+00:00
-- url     : https://prove2.me/theorems/6b675780-f3b6-5a36-9543-002a65da431f
-- title:
--   Root Exchange: conj elem zero
-- statement:
--   The Root Exchange construction uses the conj elem zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L272-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L272-L278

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

theorem GlobalTheory.FinGL.RootExchange.conj_elem_zero {p q : Fin r} (h : p ≠ q) (t : F) {g : GL (Fin r) F} (hg : g ∈ unip F r) {i l : Fin r}
    (hil : i.val ≠ l.val) (h0 : p.val < i.val ∨ l.val < q.val) :
    ((g⁻¹ * elem h t * g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i l = 0 := by sorry
