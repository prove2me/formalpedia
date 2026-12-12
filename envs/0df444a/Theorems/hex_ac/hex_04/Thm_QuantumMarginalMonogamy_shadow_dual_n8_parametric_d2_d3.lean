-- Prove2me | Theorems.hex_ac.hex_04.Thm_QuantumMarginalMonogamy_shadow_dual_n8_parametric_d2_d3
-- name    : QuantumMarginalMonogamy.shadow_dual_n8_parametric_d2_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:02:10.69727+00:00
-- url     : https://prove2.me/theorems/ac040997-d120-5d66-9aed-4838a0f1f553
-- title:
--   Shadow dual n8 parametric d2 d3: Theorem 4.1(b): Exact parametric positive shadow-dual certificate for n = 8, d in {2, 3}:
-- statement:
--   Theorem 4.1(b): Exact parametric positive shadow-dual certificate for n = 8, d in {2, 3}:
--       unconditionally proves 35*d^3*P_4 >= 56 - 28*d + 8*d^2 - d^3 (disproving AME(8,2) and AME(8,3)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.shadow_dual_n8_parametric_d2_d3` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L358-L377

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.shadow_dual_n8_parametric_d2_d3
    (d A1 A2 A3 A4 : Int)
    (hd : d = 2 ∨ d = 3)
    (hS8 : 0 ≤ 2 - 2 * A1 + 2 * A2 - 2 * A3 + A4)
    (hW2 : 0 ≤ 28 - 7 * d * A1 + d ^ 2 * A2)
    (hW3 : 0 ≤ -56 + 21 * d * A1 - 6 * d ^ 2 * A2 + d ^ 3 * A3)
    (hT3 : 0 ≤ d ^ 3 * A3 - 56) :
    2 * (56 - 28 * d + 8 * d ^ 2 - d ^ 3) ≤ d ^ 3 * A4 := by sorry
