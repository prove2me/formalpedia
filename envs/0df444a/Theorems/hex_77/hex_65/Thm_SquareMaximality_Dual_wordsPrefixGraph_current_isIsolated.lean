-- Prove2me | Theorems.hex_77.hex_65.Thm_SquareMaximality_Dual_wordsPrefixGraph_current_isIsolated
-- name    : SquareMaximality.Dual.wordsPrefixGraph_current_isIsolated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:40.8906+00:00
-- url     : https://prove2.me/theorems/7765c40a-f290-5a96-9db9-b5bc57901598
-- title:
--   Dual: words Prefix Graph current is Isolated
-- statement:
--   The Dual construction uses the words Prefix Graph current is Isolated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1220-L1236
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1220-L1236

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.wordsPrefixGraph_current_isIsolated
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) :
    (wordsPrefixGraph G coord k).IsIsolated
      ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) := by sorry
