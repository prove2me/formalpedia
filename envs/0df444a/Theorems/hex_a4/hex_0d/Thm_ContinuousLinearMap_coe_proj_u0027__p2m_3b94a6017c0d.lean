-- Prove2me | Theorems.hex_a4.hex_0d.Thm_ContinuousLinearMap_coe_proj_u0027__p2m_3b94a6017c0d
-- name    : ContinuousLinearMap.coe_proj_u0027__p2m_3b94a6017c0d
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:13:02.597534+00:00
-- url     : https://prove2.me/theorems/a40d4cdb-270c-4379-8a79-8dd87b4052c1
-- title:
--   Continuous Linear Map: coe proj
-- statement:
--   The source theorem `ContinuousLinearMap.coe_proj'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/WithLp.lean#L17-L19

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal

theorem ContinuousLinearMap.coe_proj_u0027__p2m_3b94a6017c0d (R : Type*) {ι : Type*} [Semiring R] {φ : ι → Type*}
    [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] (i : ι) :
    ⇑(ContinuousLinearMap.proj (R := R) (φ := φ) i) = fun x ↦ x i := by sorry
