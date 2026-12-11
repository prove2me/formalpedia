-- Prove2me | Theorems.hex_c9.hex_fb.Thm_QuantumThermomajorization_pure_and_thermal_catalyst_uselessness
-- name    : QuantumThermomajorization.pure_and_thermal_catalyst_uselessness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:23.090332+00:00
-- url     : https://prove2.me/theorems/c9fb4709-3352-5c8d-8420-9295d4a49755
-- title:
--   Pure and thermal catalyst uselessness: Theorem 3 (Cor 2.1): Pure-eigenstate catalyst uselessness (C_* = 1 => cn = cd)
-- statement:
--   Theorem 3 (Cor 2.1): Pure-eigenstate catalyst uselessness (C_* = 1 => cn = cd)
--       for any non-Gibbs catalyst R = rn/rd > 1 (rd < rn): proves strict positivity
--       of the denominator D = rd*cd + cn*(rn - 2*rd) > 0 (avoiding the Gibbs-bath
--       R = C_* = 1 0/0 boundary), shows that C_* = 1 collapses numerator = D > 0
--       (exact ceiling 1), and proves numerator >= D for all R > 1, 0 < C_* <= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.pure_and_thermal_catalyst_uselessness` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L81-L100

theorem QuantumThermomajorization.pure_and_thermal_catalyst_uselessness (rn rd cn cd : Int)
    (hrd : 0 < rd) (hR : rd < rn) (hcn : 0 < cn) (hC : cn ≤ cd) :
    let D := rd * cd + cn * (rn - 2 * rd)
    -- Denominator is strictly positive for every non-Gibbs catalyst (even when cn = cd):
    0 < D ∧
    -- If C_* = 1 (cn = cd), numerator equals strictly positive denominator D (exact ratio 1):
    (cn = cd → rn * cd - cn * rd = D) ∧
    -- And numerator >= D (ceiling >= 1) with exact excess (cd - cn)*(rn - rd) >= 0:
    (rn * cd - cn * rd) - D = (cd - cn) * (rn - rd) ∧
    0 ≤ (cd - cn) * (rn - rd) := by sorry
