-- Prove2me | Theorems.hex_be.hex_d0.Thm_SpecialFunctionMonotonicity_fact_pos_eq
-- name    : SpecialFunctionMonotonicity.fact_pos_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:55:53.582294+00:00
-- url     : https://prove2.me/theorems/bed02623-c606-5b7c-a370-1a7d16ca1845
-- title:
--   Fact pos eq (ARR-2026-0QZX22PPFQ9W4B2K)
-- statement:
--   Formalized theorem `SpecialFunctionMonotonicity.fact_pos_eq` from **Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling Variance-Deficit and Pade Envelopes, O(n^-3) Wallis-Elliptic Sandwiches, and O(x^-6) Digamma-Harmonic Bounds** (`ARR-2026-0QZX22PPFQ9W4B2K`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpecialFunctionMonotonicity.lean` (`ARR-2026-0QZX22PPFQ9W4B2K`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Special-Function Inequalities and Complete Monotonicity: Gautschi-Kershaw-Wendel Kernel Thresholds, All-Step Polygamma Turan-Hankel Laws, Binet-Stirling V", AIRR.SCIENCE record ARR-2026-0QZX22PPFQ9W4B2K, https://airr.science/papers/ARR-2026-0QZX22PPFQ9W4B2K/ — src/lean/SpecialFunctionMonotonicity.lean#L51-L53

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem SpecialFunctionMonotonicity.fact_pos_eq : ∀ m : Nat, 1 ≤ m → fact m = m * fact (m - 1) := by sorry
