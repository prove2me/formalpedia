-- Prove2me | Theorems.hex_63.hex_72.Thm_SquareMaximality_Dual_ambientLabelOfFaceStarEdge_injective
-- name    : SquareMaximality.Dual.ambientLabelOfFaceStarEdge_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:34:50.67077+00:00
-- url     : https://prove2.me/theorems/63728ce2-8d74-5cc9-8f02-e3cb894626da
-- title:
--   Dual: ambient Label Of Face Star Edge injective
-- statement:
--   The Dual construction uses the ambient Label Of Face Star Edge injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L870-L880
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorTapp.lean#L870-L880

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

theorem SquareMaximality.Dual.ambientLabelOfFaceStarEdge_injective
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (T : InteriorFaceStarTree R S A i) :
    Function.Injective (ambientLabelOfFaceStarEdge T) := by sorry
