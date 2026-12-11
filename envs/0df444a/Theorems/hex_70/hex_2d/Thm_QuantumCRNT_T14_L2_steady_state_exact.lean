-- Prove2me | Theorems.hex_70.hex_2d.Thm_QuantumCRNT_T14_L2_steady_state_exact
-- name    : QuantumCRNT.T14_L2_steady_state_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:31:48.332052+00:00
-- url     : https://prove2.me/theorems/702d43fd-b7b2-52bb-b784-809a3d01153f
-- title:
--   T14 L2 steady state exact: T14: Exact L=2 steady-state trace preservation and symmetry invariance at k12 = k21:
-- statement:
--   T14: Exact L=2 steady-state trace preservation and symmetry invariance at k12 = k21:
--       Numerators p1_num + p2_num = Den, and at k12 = k21 = k, p1_num = p2_num and Im(rho12) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T14_L2_steady_state_exact` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L218-L224

theorem QuantumCRNT.T14_L2_steady_state_exact (k12 k21 Om g : Int) :
    (4 * (Om * Om) + 2 * g * k21 + k12 * k21 + k21 * k21) +
    (4 * (Om * Om) + 2 * g * k12 + k12 * k12 + k12 * k21) =
    8 * (Om * Om) + 2 * g * k12 + 2 * g * k21 + k12 * k12 + 2 * (k12 * k21) + k21 * k21 := by sorry
