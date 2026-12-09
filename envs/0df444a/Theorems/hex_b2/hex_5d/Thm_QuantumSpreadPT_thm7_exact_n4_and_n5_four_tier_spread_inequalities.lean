-- Prove2me | Theorems.hex_b2.hex_5d.Thm_QuantumSpreadPT_thm7_exact_n4_and_n5_four_tier_spread_inequalities
-- name    : QuantumSpreadPT.thm7_exact_n4_and_n5_four_tier_spread_inequalities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:02:43.695155+00:00
-- url     : https://prove2.me/theorems/b25d75c0-b8de-5f76-b5f0-30d5abac858c
-- title:
--   Thm7 exact n4 and n5 four tier spread inequalities: Theorem 7: Zero-axiom `decide` certificate for the strict four-tier maximum spread chains:
-- statement:
--   Theorem 7: Zero-axiom `decide` certificate for the strict four-tier maximum spread chains:
--       - `n = 4`: `sqrt(17) < 2*sqrt(5) < 2 + 2*sqrt(2) < 2*sqrt(6)` (squared: `17 < 20 < 12 + 8*sqrt(2) < 24`);
--       - `n = 5`: `2*sqrt(7) < sqrt(33) < 2*sqrt(5 + 2*sqrt(5)) < 2*sqrt(10)`
--                  (squared: `28 < 33 < 20 + 8*sqrt(5) < 40`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSpreadPT.thm7_exact_n4_and_n5_four_tier_spread_inequalities` from `src/lean/QuantumSpreadPhaseTransitionCore.lean` (`ARR-2026-4R1WQXW64A9RJV71`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean#L273-L280

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem QuantumSpreadPT.thm7_exact_n4_and_n5_four_tier_spread_inequalities :
    (17 < 20 ∧ (20 - 12) * (20 - 12) < 64 * 2 ∧ 64 * 2 < (24 - 12) * (24 - 12)) ∧
    (28 < 33 ∧ (33 - 20) * (33 - 20) < 64 * 5 ∧ 64 * 5 < (40 - 20) * (40 - 20)) := by sorry
