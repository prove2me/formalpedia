-- Prove2me | Theorems.hex_86.hex_28.Thm_SquareMaximality_Dual_mem_wordsPrefixVertices_of_key_lt
-- name    : SquareMaximality.Dual.mem_wordsPrefixVertices_of_key_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:15.303325+00:00
-- url     : https://prove2.me/theorems/8628a1f9-4f03-5119-966f-b8f3e5dc61de
-- title:
--   Dual: mem words Prefix Vertices of key lt
-- statement:
--   The Dual construction uses the mem words Prefix Vertices of key lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L965-L984
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L965-L984

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.mem_wordsPrefixVertices_of_key_lt
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (w : V)
    (hkey : wordsOnPageKey (coord w) <
      wordsOnPageKey (coord
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩))) :
    w ∈ wordsPrefixVertices coord k := by sorry
