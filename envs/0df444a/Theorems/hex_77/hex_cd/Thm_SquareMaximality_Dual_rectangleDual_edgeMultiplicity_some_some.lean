-- Prove2me | Theorems.hex_77.hex_cd.Thm_SquareMaximality_Dual_rectangleDual_edgeMultiplicity_some_some
-- name    : SquareMaximality.Dual.rectangleDual_edgeMultiplicity_some_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:08.316161+00:00
-- url     : https://prove2.me/theorems/77cdbbfc-bdfa-54b4-a484-7de8a9e55aef
-- title:
--   Dual: rectangle Dual edge Multiplicity some some
-- statement:
--   Exact multiplicity of an edge between two bounded dual faces.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L389-L409
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L389-L409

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

theorem SquareMaximality.Dual.rectangleDual_edgeMultiplicity_some_some
    {r s : ℕ} (f g : BoundedFace r s) :
    (rectangleDual r s).edgeMultiplicity (some f) (some g) =
      if Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1
      then 1 else 0 := by sorry
