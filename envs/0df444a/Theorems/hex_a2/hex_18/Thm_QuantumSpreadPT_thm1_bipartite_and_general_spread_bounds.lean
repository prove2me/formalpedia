-- Prove2me | Theorems.hex_a2.hex_18.Thm_QuantumSpreadPT_thm1_bipartite_and_general_spread_bounds
-- name    : QuantumSpreadPT.thm1_bipartite_and_general_spread_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:01:50.338399+00:00
-- url     : https://prove2.me/theorems/a2186181-248c-5be4-a009-aa8097c940d0
-- title:
--   Thm1 bipartite and general spread bounds: Theorem 1: Bipartite spread ceiling `4ab <= (a+b)^2`, general-graph phase transition
-- statement:
--   Theorem 1: Bipartite spread ceiling `4ab <= (a+b)^2`, general-graph phase transition
--       `3*(2n^2 - 4n + 3) > 4n^2` for all `n >= 6`, and tight additive pinning around `sqrt(2)*n`
--       for all `n >= 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSpreadPT.thm1_bipartite_and_general_spread_bounds` from `src/lean/QuantumSpreadPhaseTransitionCore.lean` (`ARR-2026-4R1WQXW64A9RJV71`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean#L38-L80

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem QuantumSpreadPT.thm1_bipartite_and_general_spread_bounds (a b n : Int) :
    ((a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) ∧ 0 ≤ (a - b) * (a - b)) ∧
    (n ≥ 6 → 4 * n * n < 3 * (2 * n * n - 4 * n + 3)) ∧
    (n ≥ 1 → 2 * (n - 1) * (n - 1) < 2 * n * n - 4 * n + 3) ∧
    (n ≥ 1 → 2 * (2 * n * n - 2 * n) < (2 * n - 1) * (2 * n - 1)) := by sorry
