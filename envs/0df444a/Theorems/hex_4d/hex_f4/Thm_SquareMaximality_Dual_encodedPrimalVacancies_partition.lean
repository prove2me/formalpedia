-- Prove2me | Theorems.hex_4d.hex_f4.Thm_SquareMaximality_Dual_encodedPrimalVacancies_partition
-- name    : SquareMaximality.Dual.encodedPrimalVacancies_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:24.207717+00:00
-- url     : https://prove2.me/theorems/4df448e4-d97e-5fdc-bdbf-f253b4e538b6
-- title:
--   Dual: encoded Primal Vacancies partition
-- statement:
--   The explicit primal vacancy set is exactly the boundary block plus all
--   interior king-component blocks.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L152-L185
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean#L152-L185

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.encodedPrimalVacancies_partition (R S : ℕ) (A : Finset Point) :
    encodedPrimalVacancies R S A =
      canonicalBoundaryPrimal R S A ∪
        Finset.univ.biUnion (canonicalInteriorPrimal R S A) := by sorry
