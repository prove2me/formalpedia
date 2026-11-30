-- Prove2me | Theorems.hex_a2.hex_d2.Thm_GlobalTheory_FinGL_RootExchange_conj_elem
-- name    : GlobalTheory.FinGL.RootExchange.conj_elem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:04.997771+00:00
-- url     : https://prove2.me/theorems/a2d251f1-2a2b-5028-a0a6-15ba15257367
-- title:
--   Root Exchange: conj elem
-- statement:
--   The Root Exchange construction uses the conj elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L161-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L161-L173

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

theorem GlobalTheory.FinGL.RootExchange.conj_elem {p q : Fin r} (h : p ≠ q) (t : F) (g : GL (Fin r) F) (i l : Fin r) :
    ((g⁻¹ * elem h t * g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i l =
      (1 : Matrix (Fin r) (Fin r) F) i l +
        ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) i p * t * (g : Matrix (Fin r) (Fin r) F) q l := by sorry
