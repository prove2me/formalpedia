-- Prove2me | Theorems.hex_6c.hex_23.Thm_SquareMaximality_Dual_rectangleDualFaceLaplacianInt_apply
-- name    : SquareMaximality.Dual.rectangleDualFaceLaplacianInt_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:22.893963+00:00
-- url     : https://prove2.me/theorems/6c231fb1-c539-523d-afeb-897d41e26895
-- title:
--   Dual: rectangle Dual Face Laplacian Int apply
-- statement:
--   Entrywise identification of the explicit dual cofactor with `4I-A` over
--   the integers.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L641-L704
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L641-L704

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

theorem SquareMaximality.Dual.rectangleDualFaceLaplacianInt_apply (R S : ℕ)
    (z w : {p // p ∈ Boundary.faceIndices R S}) :
    rectangleDualFaceLaplacianInt R S z w =
      (if z = w then 4 else 0) -
        (if Boundary.natManhattanDist z.1 w.1 = 1 then 1 else 0) := by sorry
