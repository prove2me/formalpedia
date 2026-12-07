-- Prove2me | Theorems.hex_87.hex_dd.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_discount_at_product_clock
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_discount_at_product_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:33:55.330439+00:00
-- url     : https://prove2.me/theorems/87dd9c42-fe79-5104-9cf8-d999a9a2093a
-- title:
--   The conditioned discounted reward is a killed product-clock reward
-- statement:
--   Apply the finite-history density to each positive deterministic coordinate and exponential-clock Tonelli.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_discount_at_product_clock {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (x : Time) (q : ℝ) (hq : 0 < q)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (f : ℝ → Mass) (hf : Measurable f) :
    let S : Set (Ω × ℝ) := {p | (Real.toNNReal p.2 : Mass) < Levy.firstStrictNegative X.path p.1}
    let g : Ω × ℝ → Mass := fun p =>
      ENNReal.ofReal (X.path (Real.toNNReal p.2) p.1/(x : ℝ)) * f (X.path (Real.toNNReal p.2) p.1)
    (∫⁻ p, S.indicator g p ∂(X.law (x : ℝ)).prod (expMeasure q)) =
    ∫⁻ t in Ici (0 : ℝ), (ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-(q*t)))) *
      (∫⁻ w, f (X.path (Real.toNNReal t) w) ∂C.tilted) ∂volume := by sorry
