-- Prove2me | Theorems.hex_a5.hex_11.Thm_TreeStack_MoveSignature_incoming_extend
-- name    : TreeStack.MoveSignature.incoming_extend
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T22:28:48.36819+00:00
-- url     : https://prove2.me/theorems/a5112fdb-d997-4516-82ea-f59cc5333c4b
-- title:
--   Move Signature: incoming extend
-- statement:
--   The Move Signature construction uses the incoming extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/TreeStack-Structural-Certificates-for-Stacking-on-Trees/blob/457b88b785e50a749710108a935a661a9d992348/TreeStack/Boundary.lean#L64-L72
-- source:
--   https://github.com/jfairfaxball-348/TreeStack-Structural-Certificates-for-Stacking-on-Trees/blob/457b88b785e50a749710108a935a661a9d992348/TreeStack/Boundary.lean#L64-L72

import Mathlib
import Definitions.hex_dc.hex_4c.Def_TreeStack_PebblingMove
import Definitions.hex_d4.hex_8e.Def_TreeStack_Message
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
open TreeStack.MoveSignature
variable {V : Type*} [Fintype V] {T : FiniteTree V}

theorem TreeStack.MoveSignature.incoming_extend [DecidableEq V]
    (m : MoveSignature T) {u v : V} (huv : T.graph.Adj u v) (w : V) :
    (m.extend u v huv).incoming w =
      m.incoming w + if w = v then 1 else 0 := by sorry
