-- Prove2me | Theorems.hex_95.hex_2f.Thm_SpecialFunctionMonotonicity_wallis_sqrt_step_and_gap_identity
-- name    : SpecialFunctionMonotonicity.wallis_sqrt_step_and_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:57:36.059642+00:00
-- url     : https://prove2.me/theorems/952fe635-bc62-51c1-8ed7-1c248526cb82
-- title:
--   Wallis sqrt step and gap identity: Theorem 5.1(a4): Exact square-root Wallis monotonicity step, exact difference-of-one-square
-- statement:
--   Theorem 5.1(a4): Exact square-root Wallis monotonicity step, exact difference-of-one-square
--       tier separation (n + 1/4 + 1/(32n+8))^2 - ((n+1/4)^2 + 1/16) = 1/(32n+8)^2, and
--       exact O(n^-3) rational gap f_8(n) - f_{16}(n) = 1 / (16*(4n+1)*(2n+1)) for all n : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.wallis_sqrt_step_and_gap_identity` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L553-L563

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.wallis_sqrt_step_and_gap_identity (n : Nat) :
    (8 * n ^ 2 + 4 * n + 1) * (2 * n + 2) ^ 4
      = (8 * (n + 1) ^ 2 + 4 * (n + 1) + 1) * (2 * n + 1) ^ 4 + (4 * n + 3) ∧
    (32 * n ^ 2 + 16 * n + 3) ^ 2
      = 8 * (4 * n + 1) ^ 2 * (8 * n ^ 2 + 4 * n + 1) + 1 ∧
    (32 * n ^ 2 + 16 * n + 3) * (2 * (2 * n + 1))
      = (32 * n ^ 2 + 24 * n + 5) * (4 * n + 1) + 1 := by sorry
