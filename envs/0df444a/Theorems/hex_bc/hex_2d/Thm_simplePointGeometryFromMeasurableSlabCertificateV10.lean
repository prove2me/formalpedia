-- Prove2me | Theorems.hex_bc.hex_2d.Thm_simplePointGeometryFromMeasurableSlabCertificateV10
-- name    : simplePointGeometryFromMeasurableSlabCertificateV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:41:00.402056+00:00
-- url     : https://prove2.me/theorems/bc2d3402-1012-5077-82c0-9464bef51fbe
-- title:
--   Reconstruct a positive simple point configuration from a countable slab certificate
-- statement:
--   Suppose increasing measurable slabs exhaust the space. On each slab consider measurable partitions whose cells are determined by the time label inside that slab. If a measure gives no mass to label zero and for every slab has one partition whose cell restrictions are all zero or single Dirac masses, it is a countable sum of point masses with distinct positive time labels.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Logic.Equiv.Set
open MeasureTheory Set
open scoped NNReal ENNReal Function
set_option autoImplicit false

theorem simplePointGeometryFromMeasurableSlabCertificateV10
    {E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (t : E → NNReal) (W : ℕ → Set E) (hW : ∀ k, MeasurableSet (W k))
    (hmono : Monotone W) (hcover : ⋃ k, W k = univ)
    (C : ℕ → ℕ → ℕ → Set E) (hm : ∀ k n i, MeasurableSet (C k n i))
    (hpart : ∀ k n, ⋃ i, C k n i = W k)
    (hdis : ∀ k n, Pairwise (fun i j => Disjoint (C k n i) (C k n j)))
    (hlabel : ∀ k n i x, x ∈ C k n i → ∀ y ∈ W k, t x = t y → y ∈ C k n i)
    (μ : Measure E) (hzero : μ (t ⁻¹' {0}) = 0)
    (hcert : ∀ k, ∃ n, ∀ i, μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a) :
    ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ μ = Measure.sum (fun a : A => Measure.dirac a.val) := by sorry
