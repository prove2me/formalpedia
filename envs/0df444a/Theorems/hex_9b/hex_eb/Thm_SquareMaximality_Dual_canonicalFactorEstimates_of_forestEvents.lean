-- Prove2me | Theorems.hex_9b.hex_eb.Thm_SquareMaximality_Dual_canonicalFactorEstimates_of_forestEvents
-- name    : SquareMaximality.Dual.canonicalFactorEstimates_of_forestEvents
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:30:32.698687+00:00
-- url     : https://prove2.me/theorems/9beb0e2c-35d5-5e54-9e8f-ba4b31e74c66
-- title:
--   Dual: canonical Factor Estimates of forest Events
-- statement:
--   Forest events plus the two factor estimates construct all canonical hull
--   factor data.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L142-L151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L142-L151

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.canonicalFactorEstimates_of_forestEvents
    {κ : ℝ} {A : Finset Point} {R S : ℕ}
    (hconn : (inducedGrid A).Connected)
    (d : CanonicalForestEvents A R S)
    (hneg : (rectangleDual (R + 1) (S + 1)).ForestBlockNegativeCorrelation)
    (b : CanonicalFactorBounds κ A R S) :
    Boundary.CanonicalFactorEstimates κ A R S := by sorry
