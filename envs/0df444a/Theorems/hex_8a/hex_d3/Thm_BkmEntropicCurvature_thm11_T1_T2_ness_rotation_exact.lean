-- Prove2me | Theorems.hex_8a.hex_d3.Thm_BkmEntropicCurvature_thm11_T1_T2_ness_rotation_exact
-- name    : BkmEntropicCurvature.thm11_T1_T2_ness_rotation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:10.327814+00:00
-- url     : https://prove2.me/theorems/8ad3a99a-ef97-57b5-9742-0e6c9ef0d3af
-- title:
--   Thm11 T1 T2 ness rotation exact: Theorem 11: Exact NESS rotation matrix identity for T1 = T2 (g2 = g1 = g):
-- statement:
--   Theorem 11: Exact NESS rotation matrix identity for T1 = T2 (g2 = g1 = g):
--       In orthonormal {n_hat, t_hat} = {(-2*Om, g)/s, (g, 2*Om)/s} with s^2 = g^2 + 4*Om^2,
--       R^T * [[g, 2*Om], [-2*Om, g]] * R = [[g, -2*Om], [2*Om, g]] (cleared factor s^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm11_T1_T2_ness_rotation_exact` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L181-L196

theorem BkmEntropicCurvature.thm11_T1_T2_ness_rotation_exact (g Om : Int) :
    let s2 := g * g + 4 * Om * Om
    let ny := -2 * Om
    let nz := g
    let ty := g
    let tz := 2 * Om
    -- (M_L * n)_y = g*ny + 2*Om*nz, (M_L * n)_z = -2*Om*ny + g*nz
    let lnn := ny * (g * ny + 2 * Om * nz) + nz * (-2 * Om * ny + g * nz)
    let ltt := ty * (g * ty + 2 * Om * tz) + tz * (-2 * Om * ty + g * tz)
    let lnt := ny * (g * ty + 2 * Om * tz) + nz * (-2 * Om * ty + g * tz)
    let ltn := ty * (g * ny + 2 * Om * nz) + tz * (-2 * Om * ny + g * nz)
    (lnn = g * s2) /\ (ltt = g * s2) /\ (lnt = -2 * Om * s2) /\ (ltn = 2 * Om * s2) := by sorry
