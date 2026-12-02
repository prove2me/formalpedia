-- Prove2me | Theorems.hex_74.hex_0c.Thm_SquareMaximality_Dual_simpleGraphOn_ambientBlockOfFaceStarTree
-- name    : SquareMaximality.Dual.simpleGraphOn_ambientBlockOfFaceStarTree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:58:48.910915+00:00
-- url     : https://prove2.me/theorems/740c0cdb-3727-5a4d-8214-d41dbaaf7800
-- title:
--   Dual: simple Graph On ambient Block Of Face Star Tree
-- statement:
--   The simple graph selected by the ambient labels of a face-star tree is
--   exactly that tree mapped into the rectangular dual.  Vertices outside the
--   bounded-face image are isolated.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1116-L1151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestEventsConstruction.lean#L1116-L1151

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section

theorem SquareMaximality.Dual.simpleGraphOn_ambientBlockOfFaceStarTree
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (T : InteriorFaceStarTree R S A i) :
    (rectangleDual (R + 1) (S + 1)).simpleGraphOn
        (ambientBlockOfFaceStarTree T :
          Set (RectangleEdge (R + 1) (S + 1))) =
      T.1.map (boundedDualCoreToDualVertex
        (canonicalInteriorPrimal R S A i)) := by sorry
