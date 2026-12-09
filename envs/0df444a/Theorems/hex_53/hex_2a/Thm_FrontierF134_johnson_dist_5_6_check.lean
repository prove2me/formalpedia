-- Prove2me | Theorems.hex_53.hex_2a.Thm_FrontierF134_johnson_dist_5_6_check
-- name    : FrontierF134.johnson_dist_5_6_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:37.505072+00:00
-- url     : https://prove2.me/theorems/532a2fa5-d675-57ec-a5df-4a08163fac9f
-- title:
--   Johnson dist 5 6 check: 14. Johnson J(5,2) and J(6,2) distance invariant determinant check: n=5: 1^4 * 6 = 6; n=6: 1^4 * 2 * 4 = 8
-- statement:
--   14. Johnson J(5,2) and J(6,2) distance invariant determinant check: n=5: 1^4 * 6 = 6; n=6: 1^4 * 2 * 4 = 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.johnson_dist_5_6_check` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L91-L93

theorem FrontierF134.johnson_dist_5_6_check :
    (2 * (5 - 2) : Nat) = 6 ∧ (2 * (6 - 2) : Nat) = 8 := by sorry
