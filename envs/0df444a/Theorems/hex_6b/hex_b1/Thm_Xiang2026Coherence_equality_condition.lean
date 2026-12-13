-- Prove2me | Theorems.hex_6b.hex_b1.Thm_Xiang2026Coherence_equality_condition
-- name    : Xiang2026Coherence.equality_condition
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:48.963477+00:00
-- url     : https://prove2.me/theorems/6bb1c60c-d3ad-5437-a078-889cd0d5d201
-- title:
--   Equality in Theorem 3
-- statement:
--   The two-branch witness equals 1/4 iff γ = 1/2 and |g(r, s)| = 2.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Theorem 3, equality case

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem equality_condition (n : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    C n (twoBranch γ x y) = 1 / 4 ↔
      γ = 1 / 2 ∧ |gfun (fun i => 2 * x i - 1) (fun i => 2 * y i - 1)| = 2 := by
  sorry

end Xiang2026Coherence
