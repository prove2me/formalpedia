-- Prove2me | Theorems.hex_49.hex_1f.Thm_Kyprianou_Ch05_cosineExponentialNormalisedRestrictionBoundV1
-- name    : Kyprianou.Ch05.cosineExponentialNormalisedRestrictionBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:26:13.201863+00:00
-- url     : https://prove2.me/theorems/491f4053-ac5f-5d31-866a-1604f8cf290e
-- title:
--   Jensen upper bound using a finite Levy measure restriction
-- statement:
--   The full nonnegative cosine-deficit integral dominates its restriction. Normalise that restriction to a probability measure, multiply its expected deficit by the restricted mass, and apply Jensen's inequality.
-- source:
--   Kyprianou (2006), Exercise 5.9; Jensen-Wiener argument

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cosineExponentialNormalisedRestrictionBoundV1
    (ν : Measure ℝ) (s : Set ℝ)
    (h0 : ν s ≠ 0) (htop : ν s ≠ ⊤)
    (t : ℝ) (ht : 0 ≤ t) (u : ℝ)
    (hi : Integrable (fun z => 1 - Real.cos (u * z)) ν) :
    Real.exp (-2 * t * (∫ z, 1 - Real.cos (u * z) ∂ν)) ≤
      ∫ z, Real.exp (-2 * t * ((ν s).toReal * (1 - Real.cos (u * z))))
        ∂((ν s)⁻¹ • ν.restrict s) := by sorry
