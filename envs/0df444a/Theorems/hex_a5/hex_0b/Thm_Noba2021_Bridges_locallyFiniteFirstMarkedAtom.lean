-- Prove2me | Theorems.hex_a5.hex_0b.Thm_Noba2021_Bridges_locallyFiniteFirstMarkedAtom
-- name    : Noba2021.Bridges.locallyFiniteFirstMarkedAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:36:47.67917+00:00
-- url     : https://prove2.me/theorems/a50b29e2-68b4-5471-bf51-1c4c57874fb9
-- title:
--   The first atom of a locally finite simple marked measure
-- statement:
--   Local finiteness ensures a minimising time. Before that time the measure has no mass, and simplicity identifies the measure at the first time with the single marked atom.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.locallyFiniteFirstMarkedAtom (A : Set (ℝ≥0 × ℝ)) (hA : A.Nonempty)
    (hpos : ∀ a∈A, 0 < a.1)
    (hSimple : Set.InjOn Prod.fst A)
    (hLocal : ∀ t : ℝ≥0, {a∈A | a.1≤t}.Finite) :
    let M := Measure.sum (fun a : A => Measure.dirac a.val)
    ∃ a : A, (∀ b : A, a.val.1≤b.val.1) ∧
      (∀ t<a.val.1, M.restrict (Ioc 0 t ×ˢ (univ : Set ℝ))=0) ∧
      M.restrict (Ioc 0 a.val.1 ×ˢ (univ : Set ℝ))=Measure.dirac a.val := by sorry
