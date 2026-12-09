-- Prove2me | Theorems.hex_91.hex_b7.Thm_FrontierF134_johnson_dist_rank_nullity
-- name    : FrontierF134.johnson_dist_rank_nullity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:55.586666+00:00
-- url     : https://prove2.me/theorems/91b7cd61-0467-5a82-b636-cd23d4b17530
-- title:
--   Johnson dist rank nullity
-- statement:
--   7. Johnson graph J(n,2) distance nullity identity: n + n*(n - 3)/2 = n*(n - 1)/2 for all n >= 3 (in multiplied form: 2*n + n*(n - 3) = n*(n - 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.johnson_dist_rank_nullity` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L55-L58

theorem FrontierF134.johnson_dist_rank_nullity (n : Nat) (hn : 3 ≤ n) :
    2 * n + n * (n - 3) = n * (n - 1) := by sorry
