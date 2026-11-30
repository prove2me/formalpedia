-- Prove2me | Theorems.hex_79.hex_42.Thm_iSup_edist_rpow_le_iSup_edist_chainingSeq
-- name    : iSup_edist_rpow_le_iSup_edist_chainingSeq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:09.983625+00:00
-- url     : https://prove2.me/theorems/7942c425-956f-5c94-b394-520027345620
-- title:
--   i Sup edist rpow le i Sup edist chaining Seq
-- statement:
--   The source theorem `iSup_edist_rpow_le_iSup_edist_chainingSeq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/Chaining.lean#L300-L314

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Markus Himmel
-/

/-!
# Chaining

Given finite sets `C n` that cover a set `A` at scales `ε n`, chaining approximates a point
`x ∈ C k` successively by points of `C (k - 1)`, `C (k - 2)`, ..., `C 0`. Bounds on the increments
of a process along these chains give bounds on its suprema over `A`.

## Main definitions

* `Finset.nearestPt s x`: a point of the finite set `s` that is closest to `x`.
* `chainingSeq C x k n`: the approximation of `x` at level `n`. It is `x` for `k ≤ n`, and the
  nearest point in `C n` of the approximation at level `n + 1` for `n < k`.

## Main statements

* `edist_chainingSeq_le_sum`: if each `C i` is an `ε i`-cover of `A` contained in `A` and
  `x ∈ C k`, the distance between `x` and its approximation at level `m ≤ k` is at most
  `∑ i ∈ Finset.range (k - m), ε (m + i)`.
* `edist_chainingSeq_pow_two_le`: for the scales `ε₀ * 2⁻¹ ^ i`, the approximations at level
  `m` of `x ∈ C k` and `y ∈ C n` are at distance at most `edist x y + ε₀ * 4 * 2⁻¹ ^ m`.
* `iSup_edist_le_iSup_edist_chainingSeq`: the supremum of `edist (X s) (X t)` over the pairs of
  points of `C k` at distance at most `δ` is bounded by the same supremum for their approximations
  at level `m`, plus twice the supremum of `edist (X s) (X (chainingSeq C s k m))`.

## References

* [R. Vershynin, *High-dimensional probability*, Chapter 8][vershynin2018high]
* [M. Talagrand, *Upper and lower bounds for stochastic processes*][talagrand2014]
-/


open Metric
open scoped ENNReal NNReal

variable {E : Type*}

namespace Finset

section EDist

variable [EDist E] {s : Finset E} {x y : E}

end EDist

end Finset

section NearestPt

variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {C C₁ C₂ : Finset E} {ε ε₁ ε₂ : ℝ≥0}

end NearestPt



section EDist

variable [EDist E] {x : E} {C : ℕ → Finset E} {k n : ℕ}

end EDist

variable [PseudoEMetricSpace E] {x y : E} {A : Set E} {ε : ℕ → ℝ≥0} {C : ℕ → Finset E} {k n : ℕ}

theorem iSup_edist_rpow_le_iSup_edist_chainingSeq {F : Type*} [PseudoEMetricSpace F] (m : ℕ)
    (X : E → F) (δ : ℝ≥0∞) (p : ℝ) (hp : 0 ≤ p) :
    ⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }), edist (X s) (X t) ^ p
    ≤ 2 ^ p * (⨆ (s : C k) (t : { t : C k // edist s t ≤ δ }),
        edist (X (chainingSeq C s k m)) (X (chainingSeq C t k m)) ^ p)
      + 4 ^ p * (⨆ (s : C k), edist (X s) (X (chainingSeq C s k m)) ^ p) := by sorry
