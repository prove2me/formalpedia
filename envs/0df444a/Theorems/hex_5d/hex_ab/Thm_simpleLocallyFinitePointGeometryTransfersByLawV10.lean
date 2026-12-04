-- Prove2me | Theorems.hex_5d.hex_ab.Thm_simpleLocallyFinitePointGeometryTransfersByLawV10
-- name    : simpleLocallyFinitePointGeometryTransfersByLawV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:02.356956+00:00
-- url     : https://prove2.me/theorems/5dab85c7-9ff1-51c4-9785-85dcd6f8505f
-- title:
--   Transfer the pathwise geometry of locally finite simple point measures through equality in law
-- statement:
--   On a countably separated measurable space, equality in law of two random measures transfers almost-sure representation by a countable set of atoms with positive distinct labels, provided the source is locally finite along a fixed countable measurable increasing exhaustion. No measurability of the existential atom-set assertion is assumed.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem simpleLocallyFinitePointGeometryTransfersByLawV10
    {Ω Z E : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (P : Measure Ω) (Q : Measure Z)
    (N : Ω → Measure E) (F : Z → Measure E) (hNmeas : Measurable N) (hF : Measurable F)
    (W : ℕ → Set E) (hmW : ∀ k, MeasurableSet (W k)) (hmono : Monotone W) (hcover : ⋃ k, W k = univ)
    (hfW : ∀ k, ∀ᵐ w ∂P, N w (W k) ≠ ⊤)
    (t : E → NNReal) (ht : Measurable t)
    (hA : ∀ᵐ w ∂P, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (hlaw : Measure.map F Q = Measure.map N P) :
    ∀ᵐ z ∂Q, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ F z = Measure.sum (fun a : A => Measure.dirac a.val) := by sorry
