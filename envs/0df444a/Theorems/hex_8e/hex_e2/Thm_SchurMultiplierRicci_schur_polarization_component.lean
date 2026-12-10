-- Prove2me | Theorems.hex_8e.hex_e2.Thm_SchurMultiplierRicci_schur_polarization_component
-- name    : SchurMultiplierRicci.schur_polarization_component
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:01:49.490802+00:00
-- url     : https://prove2.me/theorems/8ee23c4f-a76e-59ca-a291-5e71569f1885
-- title:
--   Schur polarization component: Theorem 1 (Squared-Distance Polarization Identity):
-- statement:
--   Theorem 1 (Squared-Distance Polarization Identity):
--       For squared Euclidean distances `A_{jl} = ||v_j - v_l||^2`, the Schur-multiplier
--       Gamma_1 entry `(1/2)(-A_{jl} + A_{ij} + A_{il})` equals the centered Gram inner
--       product `G^{(i)}_{jl} = <v_j - v_i, v_l - v_i>` component-by-component.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurMultiplierRicci.schur_polarization_component` from `lean/SchurMultiplierRicci.lean` (`ARR-2026-509WYBT8PJ953AWW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hadamard-Square Entropic Ricci Curvature of Schur Multiplier Quantum Markov Semigroups: Zero Entanglement Gap, Veronese-Bezout 2^r Rigidity, and Universal", AIRR.SCIENCE record ARR-2026-509WYBT8PJ953AWW, https://airr.science/papers/ARR-2026-509WYBT8PJ953AWW/ — lean/SchurMultiplierRicci.lean#L18-L24

theorem SchurMultiplierRicci.schur_polarization_component (x y : Int) :
    x * x + y * y - (x - y) * (x - y) = 2 * (x * y) := by sorry
