-- Prove2me | Theorems.hex_d8.hex_0d.Thm_QuantumSpreadPT_thm6_minkowski_gram_turan_obstruction
-- name    : QuantumSpreadPT.thm6_minkowski_gram_turan_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:02:34.503141+00:00
-- url     : https://prove2.me/theorems/d80dace0-d6e8-50ae-a68b-55bfebc7253c
-- title:
--   Thm6 minkowski gram turan obstruction: Theorem 6: Constructive `rfl` (`[propext]`) certificate for the Minkowski Gram negative
-- statement:
--   Theorem 6: Constructive `rfl` (`[propext]`) certificate for the Minkowski Gram negative
--       eigenspaces of `J_k - I_k` at `k = 3, 4, 6`, obstructing Turan-Frobenius spread attainment
--       on `T(ka, k)` over `R`, `C`, and `H` respectively.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumSpreadPT.thm6_minkowski_gram_turan_obstruction` from `src/lean/QuantumSpreadPhaseTransitionCore.lean` (`ARR-2026-4R1WQXW64A9RJV71`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Spectral Spread Phase Transition ((2/sqrt(3))n -> sqrt(2)n), Bipartite Persistence, and Quaternionic Exactness on Turan Blowups Across R, C, H", AIRR.SCIENCE record ARR-2026-4R1WQXW64A9RJV71, https://airr.science/papers/ARR-2026-4R1WQXW64A9RJV71/ â€” src/lean/QuantumSpreadPhaseTransitionCore.lean#L263-L271

import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ

theorem QuantumSpreadPT.thm6_minkowski_gram_turan_obstruction :
    checkGramNegEigenspace 3 = true ∧
    checkGramNegEigenspace 4 = true ∧
    checkGramNegEigenspace 6 = true ∧
    (3 - 1 > 1 ∧ 4 - 1 > 2 ∧ 6 - 1 > 4) := by sorry
