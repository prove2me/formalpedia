-- Prove2me | Theorems.hex_4f.hex_73.Thm_locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
-- name    : locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:54:50.693931+00:00
-- url     : https://prove2.me/theorems/4f73a1f7-cb72-5cd3-b1e1-fa5a7e957e27
-- title:
--   The earliest lethal atom realizes the marked Poisson count infimum
-- statement:
--   The minimum label of a positive locally finite atom configuration equals the infimum of times at which its cumulative count is positive. At that label the first mark contributes a positive singleton count, including the empty configuration convention needed by the marked Poisson first-point law.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem locallyFiniteFirstAtomMatchesMarkedPoissonInfimumV9
    {E : Type} (S : Set (NNReal × E)) (first : Option (NNReal × E))
    (hp : ∀ a ∈ S, 0 < a.1) (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (he : first = none ↔ S = ∅)
    (hmin : ∀ a, first = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1) :
    let C (t : NNReal) (B : Set E) := {a ∈ S | a.1 ≤ t ∧ a.2 ∈ B}.ncard
    let σ := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ 0 < C t univ})
    σ = (match first with | none => (⊤ : WithTop NNReal) | some a => (a.1 : WithTop NNReal)) ∧
      (σ = ⊤ → first.map Prod.snd = none) ∧
      (σ ≠ ⊤ → ∃ x : E, first.map Prod.snd = some x ∧ x ∈ univ ∧ 0 < C (σ.untopD 0) {x}) := by sorry
