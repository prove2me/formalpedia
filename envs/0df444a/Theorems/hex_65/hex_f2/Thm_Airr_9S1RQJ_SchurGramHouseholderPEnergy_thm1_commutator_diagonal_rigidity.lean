-- Prove2me | Theorems.hex_65.hex_f2.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm1_commutator_diagonal_rigidity
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:57:05.165928+00:00
-- url     : https://prove2.me/theorems/65f2244c-f20d-500b-88f3-ce0cbfd3f399
-- title:
--   Thm1 commutator diagonal rigidity: **Theorem 1(b) (Diagonal Rigidity `P_{0,0} = P_{k,k}`):**
-- statement:
--   **Theorem 1(b) (Diagonal Rigidity `P_{0,0} = P_{k,k}`):**
--   Under zero leakage (`L_0 = 0`), `(P_{0,0} - P_{k,k}) * P_{0,k} = 0` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L143-L157

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r) :
    (normSqFin a - normSqFin c) * normSqFin b = 0 := by sorry
