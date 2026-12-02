-- Prove2me | Theorems.hex_a2.hex_8b.Thm_SquareMaximality_Dual_map_canonicalBoundaryFaceLaplacianInt
-- name    : SquareMaximality.Dual.map_canonicalBoundaryFaceLaplacianInt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:34.986386+00:00
-- url     : https://prove2.me/theorems/a28b1f3c-3550-5c9d-ae13-7924a1d4f967
-- title:
--   Dual: map canonical Boundary Face Laplacian Int
-- statement:
--   The Dual construction uses the map canonical Boundary Face Laplacian Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L954-L969
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L954-L969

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

theorem SquareMaximality.Dual.map_canonicalBoundaryFaceLaplacianInt
    (R S : ℕ) (A : Finset Point)
    (p : BoundaryContractionPresentation R S A) :
    (Int.castRingHom ℝ).mapMatrix
        (canonicalBoundaryFaceLaplacianInt R S A p) =
      Boundary.fourIminusAdjacency
        (Boundary.unmarkedFaces R S
          (canonicalBoundaryNaturalVacancies R S A)) := by sorry
