-- Prove2me | Theorems.hex_90.hex_08.Thm_quintupleRectangleAndOccupationPreservedByPathVersionsV1
-- name    : quintupleRectangleAndOccupationPreservedByPathVersionsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:14:05.330644+00:00
-- url     : https://prove2.me/theorems/90085e79-80c1-59ed-bf2f-255da4e44e3a
-- title:
--   Quintuple-event and occupation invariance under path versions
-- statement:
--   Replacing a path by an indistinguishable version and its left-limit process by a version agreeing at all strictly positive times preserves both the positive-overshoot rectangle probability and the pre-passage occupation integral.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, path version invariance

import Mathlib
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem quintupleRectangleAndOccupationPreservedByPathVersionsV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Pi : Measure ℝ)
    (X Xleft Y Yleft : NNReal → Omega → ℝ)
    (hEq : ∀ᵐ w ∂P, (∀ t : NNReal, Y t w = X t w) ∧
      ∀ t : NNReal, 0 < t → Yleft t w = Xleft t w)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (x : ℝ) (hx : 0 < x) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (hAu : ∀ u : ℝ, u ∈ Au → 0 < u) :
    let event (A Aleft : NNReal → Omega → ℝ) : Set Omega :=
      {w | let lifetime : Omega → WithTop NNReal := fun _ => ⊤
        let tau := Kyprianou.Ch05.passageFiniteTime A lifetime x w
        let g := lastMaximumContactBeforeUpcrossing A x w
        let high := maximumBeforeUpcrossing A x w
        Kyprianou.Ch05.PassageFinite A lifetime x w ∧
          (tau-g) ∈ At ∧ g ∈ As ∧ (A tau w-x) ∈ Au ∧
          (x-Aleft tau w) ∈ Av ∧ (x-high) ∈ Ay}
    let occ (A Aleft : NNReal → Omega → ℝ) : ENNReal :=
      ∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
        let t := u.toNNReal
        let g := sSup {r : NNReal | r < t ∧ A r w = Kyprianou.Ch06.runningMaximum A r w}
        let high := sSup {h : ℝ | ∃ r : NNReal, r < t ∧ h = A r w}
        let d := high - Aleft t w
        if (t-g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x-high) ∈ Ay ∧ (x-high+d) ∈ Av
        then Pi {z : ℝ | 0 < z-(x-high+d) ∧ z-(x-high+d) ∈ Au} else 0 ∂volume ∂P
    P (event X Xleft) = P (event Y Yleft) ∧ occ X Xleft = occ Y Yleft := by sorry
