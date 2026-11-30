-- Prove2me | Theorems.hex_c9.hex_cb.Thm_Auto_aux_reduction_hzero_sum_integral_slots
-- name    : Auto.aux_reduction_hzero_sum_integral_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:04.444574+00:00
-- url     : https://prove2.me/theorems/c9cbe9b2-51f8-5353-8621-377e886037b1
-- title:
--   Auto: aux reduction hzero sum integral slots
-- statement:
--   The finite sum of height-zero integrands is controlled by all slot products.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4484-L4506
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L4484-L4506

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_hzero_sum_integral_slots (D : ReductionData)
    (j : ℤ) (w0 w1 : ℝ) :
    (∫ p : ℝ, ∑ q ∈ D.triples,
      aux_reduction_hzero_integrand D q j w0 w1 p) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        ∑ q ∈ D.triples, ∑ slot : Fin 8,
          aux_reductionBracketTerm D 0 (q, slot) j (w0 - w1, w0 + w1) := by sorry
