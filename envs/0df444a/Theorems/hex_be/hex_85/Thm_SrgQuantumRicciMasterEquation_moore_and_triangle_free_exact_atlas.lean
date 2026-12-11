-- Prove2me | Theorems.hex_be.hex_85.Thm_SrgQuantumRicciMasterEquation_moore_and_triangle_free_exact_atlas
-- name    : SrgQuantumRicciMasterEquation.moore_and_triangle_free_exact_atlas
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:52:08.486604+00:00
-- url     : https://prove2.me/theorems/be85e600-b253-503d-bb5a-95270a471f3f
-- title:
--   Moore and triangle free exact atlas: Theorem 8: Exact atlas of all seven known triangle-free SRGs plus hypothetical Moore-57
-- statement:
--   Theorem 8: Exact atlas of all seven known triangle-free SRGs plus hypothetical Moore-57.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SrgQuantumRicciMasterEquation.moore_and_triangle_free_exact_atlas` from `lean/SrgQuantumRicciMasterEquation.lean` (`ARR-2026-2F5ZQCTWKZ803TTQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Strongly Regular Graph Quantum Ricci Master Equation: The mu = 2 Curvature Phase Transition, Exact Sporadic-Group Curvatures up to Fischer Fi_22, ", AIRR.SCIENCE record ARR-2026-2F5ZQCTWKZ803TTQ, https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/ — lean/SrgQuantumRicciMasterEquation.lean#L134-L143

theorem SrgQuantumRicciMasterEquation.moore_and_triangle_free_exact_atlas :
    -- mu = 1: 4*kappa = 4 - 2k
    (4 - 2 * 2 = 0 ∧ 4 - 2 * 3 = -2 ∧ 4 - 2 * 7 = -10 ∧ 4 - 2 * 57 = -110) ∧
    -- mu >= 2: parabola margin (2k*mu - 4k + 4*mu)*v - 4*mu > 0 for Clebsch, Gewirtz, M22, Higman-Sims
    ((2 * 5 * 2 - 4 * 5 + 4 * 2) * 16 > 4 * 2 ∧
     (2 * 10 * 2 - 4 * 10 + 4 * 2) * 56 > 4 * 2 ∧
     (2 * 16 * 4 - 4 * 16 + 4 * 4) * 77 > 4 * 4 ∧
     (2 * 22 * 6 - 4 * 22 + 4 * 6) * 100 > 4 * 6) := by sorry
