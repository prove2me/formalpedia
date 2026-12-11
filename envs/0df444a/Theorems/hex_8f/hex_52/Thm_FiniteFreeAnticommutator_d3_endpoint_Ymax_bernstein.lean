-- Prove2me | Theorems.hex_8f.hex_52.Thm_FiniteFreeAnticommutator_d3_endpoint_Ymax_bernstein
-- name    : FiniteFreeAnticommutator.d3_endpoint_Ymax_bernstein
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:35:49.333771+00:00
-- url     : https://prove2.me/theorems/8f52c4c1-a9af-5d38-93a3-79bfddce7fab
-- title:
--   D3 endpoint Ymax bernstein: Theorem 3.1(b) — Step 6 (Exact Bernstein Decomposition at `Y = Y_max`)
-- statement:
--   Theorem 3.1(b) — Step 6 (Exact Bernstein Decomposition at `Y = Y_max`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeAnticommutator.d3_endpoint_Ymax_bernstein` from `src/lean/FiniteFreeAnticommutator.lean` (`ARR-2026-7V8XVAWJ618FDAKZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Christoffel-Darboux Duality, and Universal Weingarten Structure of the Finite Free Anticommutator", AIRR.SCIENCE record ARR-2026-7V8XVAWJ618FDAKZ, https://airr.science/papers/ARR-2026-7V8XVAWJ618FDAKZ/ — src/lean/FiniteFreeAnticommutator.lean#L220-L236

theorem FiniteFreeAnticommutator.d3_endpoint_Ymax_bernstein (ta u V s : Int) :
    let K  := 1 - u * u
    let L  := ta * u - 1
    let s3 := ta * ta * ta - 3 * ta + 2 * u
    let W  := -2 * V * L * s
    let lhs :=
      (ta * ta - 1) * (8 * K * (W * W) * (u * W - 3 * ta * V * K)) +
      K * (8 * s3 * (3 * W - V * K) - 24 * (ta * ta - 1) * (ta - u) * W) *
        (-(W * W) - 2 * V * L * W)
    let Q0 := -K * s3
    let Q1 := -(ta * ta - 1) * (ta * (3 - u * u) - 2 * u)
    let M  := -(ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
                ta * (6 * u * u + 3) - u * u * u - 2 * u)
    lhs = 32 * (V * V * V) * K * s * (L * L) *
      (Q0 * ((1 - s) * (1 - s)) + 2 * M * s * (1 - s) + Q1 * (s * s)) := by sorry
