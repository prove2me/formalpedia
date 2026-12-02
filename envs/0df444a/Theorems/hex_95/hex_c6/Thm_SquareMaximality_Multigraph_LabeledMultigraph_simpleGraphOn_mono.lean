-- Prove2me | Theorems.hex_95.hex_c6.Thm_SquareMaximality_Multigraph_LabeledMultigraph_simpleGraphOn_mono
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.simpleGraphOn_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:19.603563+00:00
-- url     : https://prove2.me/theorems/95c6ea18-cf0a-5ee0-8f36-f8f0f663729a
-- title:
--   Labeled Multigraph: simple Graph On mono
-- statement:
--   The Labeled Multigraph construction uses the simple Graph On mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L47-L50
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean#L47-L50

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)

theorem SquareMaximality.Multigraph.LabeledMultigraph.simpleGraphOn_mono {F F' : Set E} (hFF' : F ⊆ F') :
    G.simpleGraphOn F ≤ G.simpleGraphOn F' := by sorry
