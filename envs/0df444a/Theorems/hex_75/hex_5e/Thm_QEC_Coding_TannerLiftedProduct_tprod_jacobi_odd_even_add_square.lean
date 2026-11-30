-- Prove2me | Theorems.hex_75.hex_5e.Thm_QEC_Coding_TannerLiftedProduct_tprod_jacobi_odd_even_add_square
-- name    : QEC.Coding.TannerLiftedProduct.tprod_jacobi_odd_even_add_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T21:52:18.02311+00:00
-- url     : https://prove2.me/theorems/755ea95e-b6e8-4d7c-abe4-790688e4fabc
-- title:
--   Tanner Lifted Product: tprod jacobi odd even add square
-- statement:
--   Splitting positive integers into odd and even exponents splits the full
--   plus-square product into the two Jacobi subsequences.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaProduct.lean#L473-L499
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/JacobiThetaProduct.lean#L473-L499

import Definitions.hex_17.hex_5b.Def_QEC_Coding_ExpanderCodes_FourSquareTheta
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology

theorem QEC.Coding.TannerLiftedProduct.tprod_jacobi_odd_even_add_square :
    (∏' n : ℕ,
        ((1 : ℚ⟦X⟧) + PowerSeries.X ^ (2 * n + 1)) ^ 2) *
      (∏' n : ℕ,
        ((1 : ℚ⟦X⟧) + PowerSeries.X ^ (2 * (n + 1))) ^ 2) =
      jacobiAllPlusSquareProduct := by sorry
