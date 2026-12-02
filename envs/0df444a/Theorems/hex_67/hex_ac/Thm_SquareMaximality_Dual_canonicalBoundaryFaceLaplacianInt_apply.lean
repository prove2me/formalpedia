-- Prove2me | Theorems.hex_67.hex_ac.Thm_SquareMaximality_Dual_canonicalBoundaryFaceLaplacianInt_apply
-- name    : SquareMaximality.Dual.canonicalBoundaryFaceLaplacianInt_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:32.699601+00:00
-- url     : https://prove2.me/theorems/67ac140c-783d-5c70-a3aa-2e73fb3e9d50
-- title:
--   Dual: canonical Boundary Face Laplacian Int apply
-- statement:
--   Entrywise cofactor identification supplied by the explicit contraction
--   presentation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L900-L952
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L900-L952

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
noncomputable section
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexFintype
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexDecidableEq

theorem SquareMaximality.Dual.canonicalBoundaryFaceLaplacianInt_apply
    (R S : ℕ) (A : Finset Point)
    (p : BoundaryContractionPresentation R S A)
    (z w : CanonicalBoundaryUnmarkedFace R S A) :
    canonicalBoundaryFaceLaplacianInt R S A p z w =
      (if z = w then 4 else 0) -
        (if Boundary.natManhattanDist z.1 w.1 = 1 then 1 else 0) := by sorry
