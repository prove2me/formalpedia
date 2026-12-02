-- Prove2me | Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
-- name    : SquareMaximality.Boundary.mem_interiorComponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:51.871104+00:00
-- url     : https://prove2.me/theorems/77464e10-78e2-5d59-b846-319e2c1e6be9
-- title:
--   Boundary: mem interior Component
-- statement:
--   The Boundary construction uses the mem interior Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L38-L44
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Components.lean#L38-L44

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_b5.hex_1f.Def_SquareMaximality_Boundary_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SimpleGraph

theorem SquareMaximality.Boundary.mem_interiorComponent
    {R S : ℕ} {V : Finset LatticePoint}
    {c : InteriorComponentIndex R S V} {p : LatticePoint} :
    p ∈ interiorComponent R S V c ↔
      ∃ hp : p ∈ V, (kingGraph V).connectedComponentMk ⟨p, hp⟩ = c.1 := by sorry
