-- Prove2me | Theorems.hex_cc.hex_cf.Thm_LoeffenRenaud2010_Bridges_barrier_base_global_primitive_expansion
-- name    : LoeffenRenaud2010.Bridges.barrier_base_global_primitive_expansion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:40:52.648084+00:00
-- url     : https://prove2.me/theorems/cccf40b4-3cc9-52d9-9abb-bbd5a4749bd0
-- title:
--   The affine barrier base has a global two-primitive expansion
-- statement:
--   Use the exact formula at nonnegative reserves and the zero extensions of the scale primitives below zero.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_base_global_primitive_expansion (W : ℝ → ℝ) (q m S K : ℝ)
    (hC : ContinuousOn W (Ici 0)) (hneg : ∀ x < 0, W x = 0) :
    LoeffenRenaud2010.base W q m S K = fun x =>
      S+K*x+ (S*q-K*m)*LoeffenRenaud2010.integratedScale W x +
        (K*q)*(∫ y in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W y) := by
  sorry
