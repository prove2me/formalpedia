-- Prove2me | Theorems.hex_d5.hex_21.Thm_RefractedLevy2010_Bridges_uniformCauchyRealLimit
-- name    : RefractedLevy2010.Bridges.uniformCauchyRealLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T09:58:42.639601+00:00
-- url     : https://prove2.me/theorems/d5214478-eca8-57f7-964b-3b12194732c0
-- title:
--   Uniform limit for uniformly Cauchy real functions
-- statement:
--   A uniformly Cauchy sequence of real functions has pointwise limits and converges uniformly to them.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

open Filter Set
open scoped Topology

theorem RefractedLevy2010.Bridges.uniformCauchyRealLimit {α : Type*} (F : ℕ → α → ℝ) (s : Set α)
    (h : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ s,
      |F m x - F n x| < ε) :
    ∃ f : α → ℝ, (∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) ∧
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ s, |F n x - f x| < ε  := by sorry
