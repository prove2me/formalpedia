-- Prove2me | Theorems.hex_7b.hex_63.Thm_FrontierF134_cp_lap_factor_step
-- name    : FrontierF134.cp_lap_factor_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:37.679976+00:00
-- url     : https://prove2.me/theorems/7b63a901-9484-5c6e-9521-f7ba2f67051e
-- title:
--   Cp lap factor step
-- statement:
--   4. Scalar divisibility relation for consecutive CP(n) Laplacian invariant factors: (4*(n - 1)) divides (4*n*(n - 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp_lap_factor_step` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L36-L39

theorem FrontierF134.cp_lap_factor_step (n : Nat) :
    (4 * (n - 1)) ∣ (4 * n * (n - 1)) := by sorry
