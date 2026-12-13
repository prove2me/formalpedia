-- Prove2me | Theorems.hex_a2.hex_be.Thm_RefractedLevy2010_Bridges_finiteNextPole
-- name    : RefractedLevy2010.Bridges.finiteNextPole
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:03.51791+00:00
-- url     : https://prove2.me/theorems/a2be7d05-65b5-5053-b48a-7b81dc6b39b0
-- title:
--   Every non-maximal distinct pole has an immediate successor
-- statement:
--   Every non-maximal distinct pole has an immediate successor.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Finset
noncomputable section

theorem RefractedLevy2010.Bridges.finiteNextPole {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (h : Function.Injective a) (i₀ : ι) (h0 : a i₀ = 0) (hNeg : ∀ i ≠ i₀, a i < 0) :
    ∃ succ : ι → ι, (∀ i ≠ i₀,
      a i < a (succ i) ∧ (∀ j, a j ≤ a i ∨ a (succ i) ≤ a j)) ∧
      (∀ t < (0:ℝ), (∀ i, t ≠ a i) → (∃ i, a i < t) →
        ∃ i ≠ i₀, t ∈ Ioo (a i) (a (succ i)) )  := by sorry
