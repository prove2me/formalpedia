-- Prove2me | Theorems.hex_c1.hex_8b.Thm_SquareMaximality_ClosedWalk_position_fst_eq_sum
-- name    : SquareMaximality.ClosedWalk.position_fst_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:40.522405+00:00
-- url     : https://prove2.me/theorems/c18b635d-8583-5f12-b00e-daf734e0b234
-- title:
--   Closed Walk: position fst eq sum
-- statement:
--   The Closed Walk construction uses the position fst eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L61-L63
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L61-L63

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_fst_eq_sum {n t : ℕ} (ω : Word n) :
    (position ω t).1 = ∑ j ∈ Finset.range t, (stepAt ω j).1 := by sorry
