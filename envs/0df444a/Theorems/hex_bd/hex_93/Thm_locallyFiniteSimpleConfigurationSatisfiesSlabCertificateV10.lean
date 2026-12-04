-- Prove2me | Theorems.hex_bd.hex_93.Thm_locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10
-- name    : locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:50:57.679865+00:00
-- url     : https://prove2.me/theorems/bd93adeb-2a0d-5385-a53d-e334275b6404
-- title:
--   Finite marked point configurations satisfy measurable floor-mesh certificates on every slab
-- statement:
--   If a random measure is almost surely represented by distinct atoms with positive distinct time labels, and is finite on each specified measurable slab, then almost surely each slab admits a mesh of time-label cells on which all restrictions are zero or a single Dirac mass. This does not assume any Poisson law.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.15; Chapter 2 Poisson point family construction

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.Floor
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem locallyFiniteSimpleConfigurationSatisfiesSlabCertificateV10
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (N : Ω → Measure E)
    (t : E → NNReal) (ht : Measurable t)
    (hA : ∀ᵐ w ∂P, ∃ A : Set E, A.Countable ∧ (∀ a ∈ A, 0 < t a) ∧
      (∀ a ∈ A, ∀ b ∈ A, t a = t b → a = b) ∧ N w = Measure.sum (fun a : A => Measure.dirac a.val))
    (W : ℕ → Set E) (hmW : ∀ k, MeasurableSet (W k)) (hfW : ∀ k, ∀ᵐ w ∂P, N w (W k) ≠ ⊤) :
    let C (k n i : ℕ) := W k ∩ {a | ⌊((n:ℝ)+1)*(t a:ℝ)⌋₊ = i}
    ∀ᵐ w ∂P, (N w) (t ⁻¹' {0}) = 0 ∧ (∀ k, N w (W k) ≠ ⊤) ∧
      ∀ k, ∃ n, ∀ i, (N w).restrict (C k n i) = 0 ∨ ∃ a, (N w).restrict (C k n i) = Measure.dirac a := by sorry
