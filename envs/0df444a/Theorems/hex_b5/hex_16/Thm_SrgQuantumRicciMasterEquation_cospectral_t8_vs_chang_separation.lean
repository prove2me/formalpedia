-- Prove2me | Theorems.hex_b5.hex_16.Thm_SrgQuantumRicciMasterEquation_cospectral_t8_vs_chang_separation
-- name    : SrgQuantumRicciMasterEquation.cospectral_t8_vs_chang_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:52:25.795748+00:00
-- url     : https://prove2.me/theorems/b51631b3-17b7-51d3-b7a0-ea9edef643db
-- title:
--   Cospectral t8 vs chang separation: Theorem 16: Exact four-way excited BSM separation of all four cospectral `srg(28, 12, 6, 4)`
-- statement:
--   Theorem 16: Exact four-way excited BSM separation of all four cospectral `srg(28, 12, 6, 4)`
--   graphs (`T(8)`, `Chang_1`, `Chang_2`, `Chang_3`):
--   - Universal ring reductions in `Z[x]` (hence over `R`) for `16*f(x) = 4*(x^2 - 6x) + 88`:
--     - Modulo `x^2 - 2x - 4` (`Chang_1` local factor, root `x = 1 + sqrt(5)`):
--       `16*f(x) = 4*(x^2 - 2x - 4) + (104 - 16*x)`, hence `f(1 + sqrt(5)) = 13/2 - (1 + sqrt(5)) = 11/2 - sqrt(5)`.
--     - Modulo `x^2 - 2x - 2` (`Chang_2` local factor, root `x = 1 + sqrt(3)`):
--       `16*f(x) = 4*(x^2 - 2x - 2) + (96 - 16*x)`, hence `f(1 + sqrt(3)) = 6 - (1 + sqrt(3)) = 5 - sqrt(3)`.
--   - Exact evaluations `f(3) = 13/4` (`Chang_3` parabola vertex) and `f(4) = 7/2` (`T(8)`).
--   - Strict cleared-integer ordering `43/28 < 13/4 < 11/2 - sqrt(5) < 5 - sqrt(3) < 7/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SrgQuantumRicciMasterEquation.cospectral_t8_vs_chang_separation` from `lean/SrgQuantumRicciMasterEquation.lean` (`ARR-2026-2F5ZQCTWKZ803TTQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Universal Strongly Regular Graph Quantum Ricci Master Equation: The mu = 2 Curvature Phase Transition, Exact Sporadic-Group Curvatures up to Fischer Fi_22, ", AIRR.SCIENCE record ARR-2026-2F5ZQCTWKZ803TTQ, https://airr.science/papers/ARR-2026-2F5ZQCTWKZ803TTQ/ — lean/SrgQuantumRicciMasterEquation.lean#L310-L328

theorem SrgQuantumRicciMasterEquation.cospectral_t8_vs_chang_separation (x : Int) :
    (4 * (x * x - 6 * x) + 88 = 4 * (x * x - 2 * x - 4) + (104 - 16 * x)) ∧
    (4 * (x * x - 6 * x) + 88 = 4 * (x * x - 2 * x - 2) + (96 - 16 * x)) ∧
    (4 * ((3 : Int) * 3 - 6 * 3) + 88 = 52 ∧ 4 * ((4 : Int) * 4 - 6 * 4) + 88 = 56) ∧
    ((5 : Int) * 16 < 9 * 9) ∧
    ((3 : Int) * 16 < 7 * 7) ∧
    ((3 : Int) * 3 < 3 * 4) ∧
    ((43 : Int) < 13 * 7) := by sorry
