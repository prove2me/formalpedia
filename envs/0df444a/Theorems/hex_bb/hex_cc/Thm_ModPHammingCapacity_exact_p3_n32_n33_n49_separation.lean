-- Prove2me | Theorems.hex_bb.hex_cc.Thm_ModPHammingCapacity_exact_p3_n32_n33_n49_separation
-- name    : ModPHammingCapacity.exact_p3_n32_n33_n49_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:16:51.325694+00:00
-- url     : https://prove2.me/theorems/bbcc71ed-31ea-5a03-b069-b00ca6ebe788
-- title:
--   Exact p3 n32 n33 n49 separation: Theorem 14: Exact Z[omega] Certification of First Crossovers (n = 32, 33) and Base Case n = 49
-- statement:
--   Theorem 14: Exact Z[omega] Certification of First Crossovers (n = 32, 33) and Base Case n = 49
--       (Theorem 4.1(3), Table 2). Directly certifies barDegP3 and barLambdaMinP3 in exact Z[omega]
--       arithmetic, proving theta_LB(G_{n, 3}) > rank_{F_3}(M^{(n, 3)}) at n = 32, 33, and 49.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ModPHammingCapacity.exact_p3_n32_n33_n49_separation` from `lean/ModPHammingCapacity.lean` (`ARR-2026-2DSFKCFZKS9KYBYH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean#L1919-L1972

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem ModPHammingCapacity.exact_p3_n32_n33_n49_separation :
    (barLambdaMinP3 32 < 0 ∧
      barDegP3 32 + (-barLambdaMinP3 32) > (rankP3 32 : Int) * (-barLambdaMinP3 32)) ∧
    (barLambdaMinP3 33 < 0 ∧
      barDegP3 33 + (-barLambdaMinP3 33) > (rankP3 33 : Int) * (-barLambdaMinP3 33)) ∧
    (barLambdaMinP3 49 < 0 ∧
      barDegP3 49 + (-barLambdaMinP3 49) > (rankP3 49 : Int) * (-barLambdaMinP3 49)) := by sorry
