-- Prove2me | Theorems.hex_5a.hex_7b.Thm_MagneticBrouwerK43_thm1_edgewise_cross_identities
-- name    : MagneticBrouwerK43.thm1_edgewise_cross_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:18:38.280546+00:00
-- url     : https://prove2.me/theorems/5a7b9360-3f89-5f66-9193-7845381c0bd2
-- title:
--   Thm1 edgewise cross identities: Theorem 1 (Bilinear Edgewise Margin & Cross-Edge Sum-of-Squares Identity)
-- statement:
--   Theorem 1 (Bilinear Edgewise Margin & Cross-Edge Sum-of-Squares Identity).
--     (a) For scaled weights `w1 <= D`, `w2 <= D`:
--         `w1 * w2 - D * (w1 + w2 - D) = (D - w1) * (D - w2) >= 0`.
--     (b) For all `A, B : Int`:
--         `A^2 - 4*A*B + 4*B^2 = (A - 2*B)^2 >= 0`,
--         mechanizing `2 * sqrt(d * w * (1 - w)) - (1/2) * d * (1 - w) <= 2 * w`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticBrouwerK43.thm1_edgewise_cross_identities` from `src/lean/MagneticBrouwerK43Core.lean` (`ARR-2026-7QWGVECCR7953SDG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Breakdown of Brouwer's Laplacian Conjecture over Signed, Complex Magnetic, and Quaternionic Graphs: The Exact (3/2^(7/3)) k^(4/3) Asymptotic Law and Fixed", AIRR.SCIENCE record ARR-2026-7QWGVECCR7953SDG, https://airr.science/papers/ARR-2026-7QWGVECCR7953SDG/ (DOI: 10.5281/zenodo.24731535) â€” src/lean/MagneticBrouwerK43Core.lean#L22-L51

theorem MagneticBrouwerK43.thm1_edgewise_cross_identities
    (D w1 w2 A B : Int) (h1 : w1 ≤ D) (h2 : w2 ≤ D) :
    (w1 * w2 - D * (w1 + w2 - D) = (D - w1) * (D - w2)) ∧
    (0 ≤ w1 * w2 - D * (w1 + w2 - D)) ∧
    (A * A - 4 * A * B + 4 * B * B = (A - 2 * B) * (A - 2 * B)) ∧
    (4 * A * B - A * A ≤ 4 * B * B) := by sorry
