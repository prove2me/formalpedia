-- Prove2me | Theorems.hex_57.hex_ae.Thm_SquareMaximality_Dual_interiorDeletionNaturalGraph_connected
-- name    : SquareMaximality.Dual.interiorDeletionNaturalGraph_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:35:03.130073+00:00
-- url     : https://prove2.me/theorems/57ae364e-fe9f-5dd2-8a77-16216b5e0d1d
-- title:
--   Dual: interior Deletion Natural Graph connected
-- statement:
--   The natural-coordinate graph remaining after one interior component is
--   deleted is connected.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1293-L1310
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L1293-L1310

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.interiorDeletionNaturalGraph_connected
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    (interiorDeletionNaturalGraph R S A i).Connected := by sorry
