-- Prove2me | Theorems.hex_6a.hex_ef.Thm_SquareMaximality_Dual_rectangleDual_horizontal_isLink_some_some_iff
-- name    : SquareMaximality.Dual.rectangleDual_horizontal_isLink_some_some_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:34.750136+00:00
-- url     : https://prove2.me/theorems/6aef3178-9475-551a-b12a-bab42c45b825
-- title:
--   Dual: rectangle Dual horizontal is Link some some iff
-- statement:
--   Coordinate classification of a horizontal dual label between two bounded
--   faces.  The two disjuncts are the two orientations of the unordered ends.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L85-L143
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L85-L143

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

theorem SquareMaximality.Dual.rectangleDual_horizontal_isLink_some_some_iff
    {r s : ℕ} (e : HorizontalEdge r s) (f g : BoundedFace r s) :
    (rectangleDual r s).IsLink (.horizontal e) (some f) (some g) ↔
      (e.x = f.1 ∧ e.x = g.1 ∧
        e.y.1 = f.2.1 + 1 ∧ e.y.1 = g.2.1) ∨
      (e.x = g.1 ∧ e.x = f.1 ∧
        e.y.1 = g.2.1 + 1 ∧ e.y.1 = f.2.1) := by sorry
