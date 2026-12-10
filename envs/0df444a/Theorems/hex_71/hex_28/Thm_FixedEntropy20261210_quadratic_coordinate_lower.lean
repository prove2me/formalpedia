-- Prove2me | Theorems.hex_71.hex_28.Thm_FixedEntropy20261210_quadratic_coordinate_lower
-- name    : FixedEntropy20261210.quadratic_coordinate_lower
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T10:33:57.27567+00:00
-- url     : https://prove2.me/theorems/712801ad-df5e-55af-93c0-b0b763007af8
-- title:
--   Coordinate lower bound uniformly above a fixed quadratic dimension scale
-- statement:
--   For every fixed $a>0$ there is a $c_a>0$ such that for sufficiently large $T$, whenever $d\ge aT^2$, each deterministic rule using at most $T$ adaptive exact value and tangent-gradient queries has a valid fixed entropy-smooth convex objective whose output error is at least $c_aL/T$. The statement uses the closed simplex output convention and the same relative-interior oracle as the upper bound. It is the scaled coordinate construction of the serial-query proof.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026). Contribution 2, last sentence. Author note Sharp serial query bounds, Section 5 (9 December 2026). The original coordinate construction is in Aguirre–Ostrovskii, https://arxiv.org/html/2607.27476v1#S2.SS3.

import Definitions.hex_31.hex_d0.Def_FixedEntropy20261210_Oracle

open FixedEntropy20261210

theorem FixedEntropy20261210.quadratic_coordinate_lower :
    ∀ a : ℝ, 0 < a →
      ∃ c : ℝ, ∃ T₀ : ℕ, 0 < c ∧
        ∀ (d T : ℕ) (L : ℝ), 2 ≤ d → 1 ≤ T → T₀ ≤ T → 0 < L →
          a * (T : ℝ)^2 ≤ d → Unavoidable d T L (c * (L / T)) := by sorry
