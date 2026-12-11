-- Prove2me | Theorems.hex_bd.hex_38.Thm_RectangularKroneckerSharp_sharp_pole_gap_case1_one_nonscalar
-- name    : RectangularKroneckerSharp.sharp_pole_gap_case1_one_nonscalar
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:55:44.705216+00:00
-- url     : https://prove2.me/theorems/bd38c2cb-fc5b-5826-8221-99dbd26634a9
-- title:
--   Sharp pole gap case1 one nonscalar: **Sharp Case 1 (Exactly One Non-Scalar Factor, `m >= 4`, `1 <= k <= m - 1`):**
-- statement:
--   **Sharp Case 1 (Exactly One Non-Scalar Factor, `m >= 4`, `1 <= k <= m - 1`):**
--       If `dimV <= (m - k)*m^2` and `A >= (m - k)^2 + k` (since `sum_{i>=2} a_i^2 >= sum_{i>=2} a_i = k`,
--       with `B = C = m^2`), then `P(1) - P(g) >= k*(m^2 - 2*m + k + 1) >= m^2 - 2*m + 2` (equality iff `k = 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.sharp_pole_gap_case1_one_nonscalar` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L167-L191

theorem RectangularKroneckerSharp.sharp_pole_gap_case1_one_nonscalar (m k A dimV : Int)
    (hm : m ≥ 4) (hk1 : k ≥ 1) (hkm : k ≤ m - 1)
    (hV : dimV ≤ (m - k) * (m * m))
    (hA : A ≥ (m - k) * (m - k) + k) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + 2 * (m * m) - 3)) ≥
    m * m - 2 * m + 2 := by sorry
