-- Prove2me | Theorems.hex_bf.hex_50.Thm_GlobalTheory_FinGL_RootExchange_conj_elem_mem_unip
-- name    : GlobalTheory.FinGL.RootExchange.conj_elem_mem_unip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:55.877242+00:00
-- url     : https://prove2.me/theorems/bf507507-6d38-5f5b-8f44-2657e11efc2d
-- title:
--   Root Exchange: conj elem mem unip
-- statement:
--   The Root Exchange construction uses the conj elem mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L257-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L257-L270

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

theorem GlobalTheory.FinGL.RootExchange.conj_elem_mem_unip {p q : Fin r} (h : p ≠ q) (hpq : p.val < q.val) (t : F) {g : GL (Fin r) F}
    (hg : g ∈ unip F r) : g⁻¹ * elem h t * g ∈ unip F r := by sorry
