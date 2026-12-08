-- Prove2me | Theorems.hex_cb.hex_0c.Thm_LoeffenRenaud2010_Bridges_zero_renewal_kernel_has_zero_density
-- name    : LoeffenRenaud2010.Bridges.zero_renewal_kernel_has_zero_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:18:59.226089+00:00
-- url     : https://prove2.me/theorems/cb0c9c4f-0d77-56c4-b9fb-015cfe541760
-- title:
--   The zero renewal kernel has zero renewal density
-- statement:
--   Every nonzero-order renewal term vanishes since the convolution integrates on positive times. Its renewal total is the zeroth term, with zero density. This is the degenerate case of Lemma 2.2.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.zero_renewal_kernel_has_zero_density (f : ℝ → ℝ) (hf : ∀ x > (0 : ℝ), f x = 0) :
    ∃ z : ℝ → ℝ, LoeffenRenaud2010.LogConvex z ∧
      (∀ x ≥ (0 : ℝ),
        Summable (fun n : ℕ => LoeffenRenaud2010.renewalPower f n x) ∧
        IntervalIntegrable z volume 0 x ∧
        (∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) =
          1 + ∫ s in (0 : ℝ)..x, z s) := by
  sorry
