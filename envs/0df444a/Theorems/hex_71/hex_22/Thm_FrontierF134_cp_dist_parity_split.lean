-- Prove2me | Theorems.hex_71.hex_22.Thm_FrontierF134_cp_dist_parity_split
-- name    : FrontierF134.cp_dist_parity_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:49.471547+00:00
-- url     : https://prove2.me/theorems/712257ba-2f48-5f92-9b2e-34baf91831e2
-- title:
--   Cp dist parity split: 6. Cocktail party CP(n) distance parity split: odd n gives 2 | (n - 1); even n gives (n - 1) mod 2 = 1
-- statement:
--   6. Cocktail party CP(n) distance parity split: odd n gives 2 | (n - 1); even n gives (n - 1) mod 2 = 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp_dist_parity_split` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L47-L51

theorem FrontierF134.cp_dist_parity_split (n : Nat) :
    (n % 2 = 1 → (n - 1) % 2 = 0) ∧ (n % 2 = 0 → 1 ≤ n → (n - 1) % 2 = 1) := by sorry
