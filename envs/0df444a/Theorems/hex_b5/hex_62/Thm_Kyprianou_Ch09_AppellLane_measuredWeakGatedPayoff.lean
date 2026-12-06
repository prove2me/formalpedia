-- Prove2me | Theorems.hex_b5.hex_62.Thm_Kyprianou_Ch09_AppellLane_measuredWeakGatedPayoff
-- name    : Kyprianou.Ch09.AppellLane.measuredWeakGatedPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T22:19:48.587234+00:00
-- url     : https://prove2.me/theorems/b562be6e-82b7-5041-b022-08e5009338a8
-- title:
--   Measured weak first-passage gated payoff
-- statement:
--   Compare the weak passage and the observed running maximum, removing the null clock tie.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory Filter Set Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- The survival-gated, restarted signed test is the actual upper-threshold test.
The extra a.e. identity replaces the fresh observer by the actual supremum. -/

theorem Kyprianou.Ch09.AppellLane.measuredWeakGatedPayoff {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (X : ℝ≥0 → Ω → ℝ)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ)
    (hG : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t))
    (hMtop : ∀ᵐ s ∂M, s ≠ ⊤)
    (hAtom : ∀ t : ℝ≥0, M {(t : WithTop ℝ≥0)} = 0)
    (hPath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t))
    (a x : ℝ) (g : ℝ → ℝ)
    (hτ : Measurable (firstWeakAbove X (a-x)))
    (hWeak : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      a-x ≤ pathSupAt X (t : WithTop ℝ≥0) w ↔
        firstWeakAbove X (a-x) w ≤ (t : WithTop ℝ≥0)) :
    let τ := firstWeakAbove X (a-x)
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let W := fun w r => X (T w+r) w - X (T w) w
    let C := {p : Ω × WithTop ℝ≥0 | τ p.1 < p.2}
    let L := fun p : Ω × WithTop ℝ≥0 =>
      g (x + X (T p.1) p.1 + G (W p.1,p.2-(T p.1 : WithTop ℝ≥0)))
    let S := fun p : Ω × WithTop ℝ≥0 => x + expMaximum X id p
    (C.indicator L =ᵐ[P.prod M] fun p => if a ≤ S p then g (S p) else 0) ∧
    ((fun p : Ω × WithTop ℝ≥0 => G ((fun s => X s p.1),p.2)) =ᵐ[P.prod M]
      expMaximum X id) := by sorry
