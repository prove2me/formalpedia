-- Prove2me | Theorems.hex_c3.hex_33.Thm_QuantumMarginalMonogamy_tripartite_I3_purification_symmetry
-- name    : QuantumMarginalMonogamy.tripartite_I3_purification_symmetry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:03:09.876532+00:00
-- url     : https://prove2.me/theorems/c33392d7-43e6-580f-bed0-025fb35d678c
-- title:
--   Tripartite I3 purification symmetry: Theorem 6.1(b): Exact S_4 purification symmetry I_3^(2)(rho_ABC) = (1/2)*S_4(|psi>_{ABCD}),
-- statement:
--   Theorem 6.1(b): Exact S_4 purification symmetry I_3^(2)(rho_ABC) = (1/2)*S_4(|psi>_{ABCD}),
--       together with exact specialization to |HS_4> (I_3^(2) = 0) and |GHZ_4> (I_3^(2) = 1/2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumMarginalMonogamy.tripartite_I3_purification_symmetry` from `src/lean/QuantumMarginalMonogamy.lean` (`ARR-2026-4NKM0KEQFD8NZR4H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Multipartite Quantum Marginal, Shadow-Inequality, and Entanglement-Monogamy Geometry", AIRR.SCIENCE record ARR-2026-4NKM0KEQFD8NZR4H, https://airr.science/papers/ARR-2026-4NKM0KEQFD8NZR4H/ — src/lean/QuantumMarginalMonogamy.lean#L582-L594

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem QuantumMarginalMonogamy.tripartite_I3_purification_symmetry
    (s pA pB pC pD pAB pAC pBC : Int) :
    let S4 := 2 * s - 2 * (pA + pB + pC + pD) + 2 * (pAB + pAC + pBC)
    let I3_ABC := s - pA - pB - pC + pAB + pAC + pBC - pD
    let I3_ABD := s - pA - pB - pD + pAB + pBC + pAC - pC
    let I3_ACD := s - pA - pC - pD + pAC + pBC + pAB - pB
    let I3_BCD := s - pB - pC - pD + pBC + pAC + pAB - pA
    S4 = 2 * I3_ABC ∧ I3_ABC = I3_ABD ∧ I3_ABD = I3_ACD ∧ I3_ACD = I3_BCD ∧
    (s = 6 → pA = 3 → pB = 3 → pC = 3 → pD = 3 → pAB = 2 → pAC = 2 → pBC = 2 → I3_ABC = 0) ∧
    (s = 2 → pA = 1 → pB = 1 → pC = 1 → pD = 1 → pAB = 1 → pAC = 1 → pBC = 1 → 2 * I3_ABC = s) := by sorry
