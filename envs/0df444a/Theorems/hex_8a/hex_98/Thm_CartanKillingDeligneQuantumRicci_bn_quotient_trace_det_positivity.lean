-- Prove2me | Theorems.hex_8a.hex_98.Thm_CartanKillingDeligneQuantumRicci_bn_quotient_trace_det_positivity
-- name    : CartanKillingDeligneQuantumRicci.bn_quotient_trace_det_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:31:09.536741+00:00
-- url     : https://prove2.me/theorems/8a985290-7bf8-5029-847b-61903dbc73d3
-- title:
--   Bn quotient trace det positivity: Theorem 17: Exact `2x2` equitable quotient `Q(B_n)` trace, determinant, and
-- statement:
--   Theorem 17: Exact `2x2` equitable quotient `Q(B_n)` trace, determinant, and
--   strict positivity of BOTH eigenvalues (positive trace, determinant, and discriminant)
--   for EVERY `n >= 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.bn_quotient_trace_det_positivity` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L362-L426

theorem CartanKillingDeligneQuantumRicci.bn_quotient_trace_det_positivity (n : Int) (hn : n ≥ 3) :
    let n2 := n * n
    let n3 := n2 * n
    let n4 := n2 * n2
    let n5 := n4 * n
    let P := 2 * n2 - 2 * n - 1
    let D := 4 * n * (2 * n - 3) * P
    let q00D := 24 * n5 - 80 * n4 + 58 * n3 + 14 * n2 - 3 * n - 4
    let q01D := -4 * (n - 2) * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q10D := -2 * (4 * n4 - 2 * n3 - 4 * n2 - 3 * n + 2)
    let q11D := 2 * (4 * n5 - 14 * n4 + 22 * n3 - 5 * n2 - 19 * n + 8)
    let trN := 16 * n4 - 30 * n3 + 6 * n2 + 11 * n - 4
    let detN := (n - 1) * (24 * n5 - 96 * n4 + 98 * n3 + 22 * n2 - 67 * n + 20)
    q00D + q11D = (2 * n - 3) * trN ∧
    q00D * q11D - q01D * q10D = 2 * n * (2 * n - 3) * P * detN ∧
    D > 0 ∧ trN > 0 ∧ detN > 0 ∧
    (q00D - q11D) * (q00D - q11D) + 4 * q01D * q10D > 0 := by sorry
