-- Prove2me | Theorems.hex_8c.hex_30.Thm_quintupleActualJumpRectangleCountV1
-- name    : quintupleActualJumpRectangleCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:50:43.020992+00:00
-- url     : https://prove2.me/theorems/8c306223-24a7-5368-bfdc-053fcd2e734e
-- title:
--   The intrinsic jump rectangle counts the unique first upcrossing
-- statement:
--   On a path started at zero with genuine left limits, the intrinsic jump measure of the quintuple pre-passage rectangle is exactly one if the first strict upcrossing lies in that rectangle, and zero otherwise.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem quintupleActualJumpRectangleCountV1
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (x : ℝ) (h0 : X 0 w = 0) (hx : 0 < x)
    (hXmeas : Measurable (fun t => X t w)) (hLmeas : Measurable (fun t => L t w))
    (hLeft : ∀ t : NNReal, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hb : ∀ t : NNReal, BddAbove {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w})
    (G : NNReal → NNReal) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAu : Au ⊆ Ioi 0)
    (hK : MeasurableSet {q : ℝ × ℝ |
      let t := q.1.toNNReal
      let g := G t
      let H := sSup {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}
      let D := H - L t w
      let V := x - H + D
      (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ H ∧ H ≤ x ∧ 0 ≤ D ∧
        (x - H) ∈ Ay ∧ V ∈ Av ∧ 0 < q.2 - V ∧ q.2 - V ∈ Au}) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    let τ := Kyprianou.Ch05.passageFiniteTime X death x w
    let H (t : NNReal) := sSup {y : ℝ | ∃ s : NNReal, s < t ∧ y = X s w}
    let K : Set (ℝ × ℝ) := {q |
      let t := q.1.toNNReal
      let g := G t
      let D := H t - L t w
      let V := x - H t + D
      (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ H t ∧ H t ≤ x ∧ 0 ≤ D ∧
        (x - H t) ∈ Ay ∧ V ∈ Av ∧ 0 < q.2 - V ∧ q.2 - V ∈ Au}
    Kyprianou.Ch04.pathJumpMeasure X L w K =
      if Kyprianou.Ch05.PassageFinite X death x w ∧
        (τ - G τ) ∈ At ∧ G τ ∈ As ∧ (X τ w - x) ∈ Au ∧ (x - L τ w) ∈ Av ∧ (x - H τ) ∈ Ay
      then 1 else 0 := by sorry
