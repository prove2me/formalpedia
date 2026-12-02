-- Prove2me | Theorems.hex_98.hex_69.Thm_SquareMaximality_Dual_key_lt_of_mem_wordsPrefixVertices
-- name    : SquareMaximality.Dual.key_lt_of_mem_wordsPrefixVertices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:30.676799+00:00
-- url     : https://prove2.me/theorems/98690377-5b43-5c84-b3f9-799113c05970
-- title:
--   Dual: key lt of mem words Prefix Vertices
-- statement:
--   The Dual construction uses the key lt of mem words Prefix Vertices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L986-L1008
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L986-L1008

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.key_lt_of_mem_wordsPrefixVertices
    {V : Type*} [Fintype V] (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) (w : V)
    (hw : w ∈ wordsPrefixVertices coord k) :
    wordsOnPageKey (coord w) <
      wordsOnPageKey (coord
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)) := by sorry
