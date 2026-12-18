-- Prove2me | Theorems.hex_bf.hex_e9.Thm_LocalDecodersFT_theorem_5_8
-- name    : LocalDecodersFT.theorem_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:46.633147+00:00
-- url     : https://prove2.me/theorems/bfe9b865-771d-5484-a5c4-f45d0f2703b7
-- title:
--   Theorem 5.8 — linear defect erosion for the toric-code decoder
-- statement:
--   For the toric-code CA decoder on $\mathbb Z^2$ with $q=3$, there is a constant $a\ge1$ with the following property. Suppose the initial error configuration is supported in $B_r(x)$ for some $r\ge1$ and $x\in\mathbb Z^2$, and the run starts from the default configuration. Then:
--   1. all defects are eliminated by some time $t\le ar$;
--   2. for all $t\ge0$, the correction and syndrome configurations are supported in $B_{ar}(x)$.
--
--   Differences from the source: none.
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Theorem 5.8, p. 43

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Theorem 5.8 (linear defect erosion; arXiv:2609.11457v2, p. 43). For the toric-code CA decoder
on `ℤ²` with `q = 3` there is `a ≥ 1` such that: if the initial error configuration is supported
in `B_r(x)` for some `r ≥ 1` and `x ∈ ℤ²` (default configuration), then (1) all defects are
eliminated by some time `t ≤ a r`, and (2) for all `t ≥ 0` the correction and syndrome
configurations are supported in `B_{a r}(x)`. -/
theorem theorem_5_8 :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ (r : ℝ), 1 ≤ r → ∀ (x : Z2) (Ex Ey : Finset Z2),
      (∀ y ∈ Ex, (z2dist y x : ℝ) ≤ r) → (∀ y ∈ Ey, (z2dist y x : ℝ) ≤ r) →
      (∃ t : ℕ, (t : ℝ) ≤ a * r ∧
        ∀ y, (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y = 0) ∧
      ∀ t : ℕ, ∀ y : Z2,
        (((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ex y ≠ 0 ∨
          (toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).ey y ≠ 0) →
            (z2dist y x : ℝ) ≤ a * r) ∧
        ((toricRun 3 (z2Indicator Ex) (z2Indicator Ey) t).s y ≠ 0 →
            (z2dist y x : ℝ) ≤ a * r) := by sorry

end LocalDecodersFT
