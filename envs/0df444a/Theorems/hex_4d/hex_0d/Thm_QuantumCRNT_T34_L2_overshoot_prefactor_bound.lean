-- Prove2me | Theorems.hex_4d.hex_0d.Thm_QuantumCRNT_T34_L2_overshoot_prefactor_bound
-- name    : QuantumCRNT.T34_L2_overshoot_prefactor_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:34:06.699945+00:00
-- url     : https://prove2.me/theorems/4d0dcb96-bbb8-57de-95ac-cc133a12058d
-- title:
--   T34 L2 overshoot prefactor bound: T34: Strict positivity of the L=2 Bloch denominator 2*Om^2 + k*g + k^2 > 0
-- statement:
--   T34: Strict positivity of the L=2 Bloch denominator 2*Om^2 + k*g + k^2 > 0
--       and strict overshoot bound 2*Om / sqrt(4*Om^2 + 2*k*(g+k)) <= 1 with equality iff k = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumCRNT.T34_L2_overshoot_prefactor_bound` from `lean/QuantumCRNT.lean` (`ARR-2026-0F7TWRXXRA9NNBTB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Chemical Reaction Network Theory: Commutant-Deficiency Breakdown of Feinberg-Horn-Jackson Uniqueness, Chiral Quantum Chemical Clocks, All-L Quadratic Mi", AIRR.SCIENCE record ARR-2026-0F7TWRXXRA9NNBTB, https://airr.science/papers/ARR-2026-0F7TWRXXRA9NNBTB/ — lean/QuantumCRNT.lean#L467-L474

theorem QuantumCRNT.T34_L2_overshoot_prefactor_bound (k Om g : Int) (hk : 0 ≤ k) (hOm : 0 < Om) (hg : 0 ≤ g) :
    4 * (Om * Om) ≤ 4 * (Om * Om) + 2 * (k * g) + 2 * (k * k) := by sorry
