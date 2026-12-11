-- Prove2me | Theorems.hex_8e.hex_9e.Thm_QuantumThermomajorization_degenerate_catalyst_amgm_sqrt_k_ceiling
-- name    : QuantumThermomajorization.degenerate_catalyst_amgm_sqrt_k_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:24:29.643471+00:00
-- url     : https://prove2.me/theorems/8e9e27cb-a1be-5b18-9850-63fae5214ec7
-- title:
--   Degenerate catalyst amgm sqrt k ceiling: Theorem 4 (Cor 2.1): Universal degenerate k-dimensional catalyst (g_C = u_k)
-- statement:
--   Theorem 4 (Cor 2.1): Universal degenerate k-dimensional catalyst (g_C = u_k)
--       AM-GM ceiling (sqrt(k) + 1)/2: for every k >= 2, multiplicity m >= 1 (m < k), and
--       top probability c_1 = a / b with a > 0, proves the exact squared AM-GM
--       defect (k*m*a^2 + b^2)^2 - 4*k*m*a^2*b^2 = (k*m*a^2 - b^2)^2 >= 0 and strict
--       positivity of the cleared denominator k*m*a^2 - 2*m*a*b + b^2 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumThermomajorization.degenerate_catalyst_amgm_sqrt_k_ceiling` from `src/lean/QuantumThermomajorization.lean` (`ARR-2026-12AJNT0NVD9WP9RK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Thermomajorization and Athermality Geometry: Supporting-Tangent Catalytic Amplification Ceilings, All-d ETO Depletion Laws, Harmonic-Geometric-Ari", AIRR.SCIENCE record ARR-2026-12AJNT0NVD9WP9RK, https://airr.science/papers/ARR-2026-12AJNT0NVD9WP9RK/ — src/lean/QuantumThermomajorization.lean#L102-L129

theorem QuantumThermomajorization.degenerate_catalyst_amgm_sqrt_k_ceiling (k m a b : Int)
    (hm : 1 ≤ m) (hmk : m < k) (ha : 0 < a) :
    -- Universal AM-GM defect for k*m*c_1 + 1/c_1 >= 2*sqrt(k*m):
    (k * m * (a * a) + b * b) * (k * m * (a * a) + b * b) - 4 * k * m * (a * a) * (b * b)
      = (k * m * (a * a) - b * b) * (k * m * (a * a) - b * b) ∧
    4 * k * m * (a * a) * (b * b) ≤ (k * m * (a * a) + b * b) * (k * m * (a * a) + b * b) ∧
    -- Strict positivity of (k - m) and denominator k*m*a^2 - 2*m*a*b + b^2:
    0 < k - m ∧
    0 < k * m * (a * a) - 2 * m * a * b + b * b := by sorry
