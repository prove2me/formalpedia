-- Prove2me | Theorems.hex_60.hex_54.Thm_measurableSimplePointSlabCertificateV10
-- name    : measurableSimplePointSlabCertificateV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:41:00.429297+00:00
-- url     : https://prove2.me/theorems/60545773-55de-59d2-aab6-894f6839d3f9
-- title:
--   Measurable slab and cell tests for a positive simple point configuration
-- statement:
--   For a countably separated mark space, the vanishing of the zero-label mass and existence on every slab of a mesh whose cell restrictions are zero or single Dirac masses define a measurable property of the random measure. The cell-test sequence can be arbitrary and needs no partition hypotheses for this direction.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem measurableSimplePointSlabCertificateV10
    {E : Type} [MeasurableSpace E] [MeasurableSpace.CountablySeparated E]
    (t : E → NNReal) (ht : Measurable t)
    (C : ℕ → ℕ → ℕ → Set E) (hm : ∀ k n i, MeasurableSet (C k n i)) :
    MeasurableSet {μ : Measure E | μ (t ⁻¹' {0}) = 0 ∧ ∀ k, ∃ n, ∀ i,
      μ.restrict (C k n i) = 0 ∨ ∃ a, μ.restrict (C k n i) = Measure.dirac a} := by sorry
