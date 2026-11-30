-- Prove2me | Theorems.hex_8d.hex_6f.Thm_clbi_integral_affine_revenue_event
-- name    : clbi_integral_affine_revenue_event
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-08T09:13:50.500752+00:00
-- url     : https://prove2.me/theorems/8d6facf7-3286-4b6b-b2e6-e85cfeb6d43d
-- title:
--   clbi_integral_affine_revenue_event
-- statement:
--   Automatically extracted helper theorem clbi_integral_affine_revenue_event from oversized parent candidate 301528b083909060eb766db4d2a2a1644f76dd3fd1fb67fac3bdd32a1814eb1f.
-- source:
--   candidate-decomposition:4d6786ca-689f-452c-8268-ee26d45fe3f2:301528b083909060eb766db4d2a2a1644f76dd3fd1fb67fac3bdd32a1814eb1f

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Theorems.hex_91.hex_76.Thm_NestedSeatAlloc_IntPolicy_revenue_succ_eq_atom_tail_pointwise
import Theorems.hex_05.hex_58.Thm_NestedSeatAlloc_IntPolicy_integral_expRevenue_mul_next_event_indicator
import Theorems.hex_87.hex_40.Thm_revenue_joint_measurable
import Theorems.hex_22.hex_cc.Thm_revenue_abs_bound
import Theorems.hex_7f.hex_89.Thm_clbi_integrable_revenue_event
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
open MeasureTheory ProbabilityTheory NestedSeatAlloc.IntPolicy

theorem clbi_integral_affine_revenue_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f q : ℕ → ℝ) (hM : IsSeatModel P X f)
    (k : ℕ) (t c : ℝ) (ht : 0 ≤ t) (hq : ∀ i, 0 ≤ q i)
    (E : Set ℝ) (hE : MeasurableSet E)
    [DecidablePred (fun ω => X (k + 1) ω ∈ E)] :
    ∫ ω, (c + revenue f q (fun i => X i ω) k t) *
        (if X (k + 1) ω ∈ E then (1 : ℝ) else 0) ∂P =
      (c + expRevenue P X f q k t) * P.real (X (k + 1) ⁻¹' E) := by sorry
