-- Prove2me | Theorems.hex_4f.hex_73.Thm_SquareMaximality_Dual_rectangleDual_degree_some
-- name    : SquareMaximality.Dual.rectangleDual_degree_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:13.230634+00:00
-- url     : https://prove2.me/theorems/4f73ce5d-17a1-5169-838b-d9cb44fd8c29
-- title:
--   Dual: rectangle Dual degree some
-- statement:
--   Every bounded face of a nondegenerate explicit rectangle has dual degree
--   four, including boundary faces (whose missing bounded neighbours are replaced
--   by parallel labels to the exterior).
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L617-L628
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L617-L628

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph

theorem SquareMaximality.Dual.rectangleDual_degree_some {R S : ℕ}
    (f : BoundedFace (R + 1) (S + 1)) :
    (rectangleDual (R + 1) (S + 1)).degree (some f) = 4 := by sorry
