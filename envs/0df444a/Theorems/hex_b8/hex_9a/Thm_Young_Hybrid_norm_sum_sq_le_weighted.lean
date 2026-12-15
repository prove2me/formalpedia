-- Prove2me | Theorems.hex_b8.hex_9a.Thm_Young_Hybrid_norm_sum_sq_le_weighted
-- name    : Young.Hybrid.norm_sum_sq_le_weighted
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.709768+00:00
-- url     : https://prove2.me/theorems/b89a9f53-213d-55b8-9176-2ad92c417245
-- title:
--   Weighted Cauchy-Schwarz with harmonic weights
-- statement:
--   Weighted Cauchy–Schwarz: $|\sum _{b \le  B} c_b x_b|^2 \le  (\sum _{b \le  B} 1/b) \sum _{b \le  B} b |x_b|^2$ when $|c_b| \le  1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L49-L74

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.norm_sum_sq_le_weighted (B : ℕ) (c x : ℕ → ℂ) (hc : ∀ b, ‖c b‖ ≤ 1) :
    ‖∑ b ∈ Icc 1 B, c b * x b‖ ^ 2 ≤
      (∑ b ∈ Icc 1 B, (1 / (b : ℝ))) * ∑ b ∈ Icc 1 B, (b : ℝ) * ‖x b‖ ^ 2 := by sorry
