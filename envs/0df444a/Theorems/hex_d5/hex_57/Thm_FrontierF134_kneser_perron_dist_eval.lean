-- Prove2me | Theorems.hex_d5.hex_57.Thm_FrontierF134_kneser_perron_dist_eval
-- name    : FrontierF134.kneser_perron_dist_eval
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:07.641697+00:00
-- url     : https://prove2.me/theorems/d55769c6-59d5-5b9d-940c-696f73048b33
-- title:
--   Kneser perron dist eval
-- statement:
--   9. Kneser graph KG(n,2) Perron eigenvalue relation: 2*(N + 2*(n-1) - 3) = n*(n-1) + 4*n - 10 for N = n*(n-1)/2 (when 2*N = n*(n-1) and n >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.kneser_perron_dist_eval` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L67-L68

theorem FrontierF134.kneser_perron_dist_eval (n N : Nat) (hN : 2 * N = n * (n - 1)) (hn : 2 ≤ n) :
    2 * (N + 2 * (n - 1) - 3) = n * (n - 1) + 4 * n - 10 := by sorry
