-- Prove2me | Theorems.hex_6f.hex_28.Thm_SpecialFunctionMonotonicity_bernoulli_convex_power_induction
-- name    : SpecialFunctionMonotonicity.bernoulli_convex_power_induction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:56:22.043078+00:00
-- url     : https://prove2.me/theorems/6f2808e0-bc2c-5bfe-a641-6c1590d7ebc3
-- title:
--   Bernoulli convex power induction: Theorem 2.1(b): Genuine Nat induction proving Bernoulli's convexity inequality
-- statement:
--   Theorem 2.1(b): Genuine Nat induction proving Bernoulli's convexity inequality
--       (1 + r)^k >= 1 + k*r for all r >= 0 and all k : Nat (and strict for r > 0, k >= 2),
--       certifying the discrete convexity core behind weighted AM-GM for -K_{s,s}(t) > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpecialFunctionMonotonicity.bernoulli_convex_power_induction` from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L123-L146

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.bernoulli_convex_power_induction (r : Int) (hr : 0 ≤ r) :
    ∀ k : Nat, 1 + (k : Int) * r ≤ (1 + r) ^ k ∧
      (0 < r → 2 ≤ k → 1 + (k : Int) * r < (1 + r) ^ k) := by sorry
