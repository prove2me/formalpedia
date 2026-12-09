-- Prove2me | Theorems.hex_92.hex_47.Thm_FrontierF134_cp_adj_dim_balance
-- name    : FrontierF134.cp_adj_dim_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:20:19.460639+00:00
-- url     : https://prove2.me/theorems/92474ed1-8082-5ee7-9429-9e78c5f27a15
-- title:
--   Cp adj dim balance: 1. Cocktail party CP(n) adjacency dimension balance: (n - 1) + 1 + n = 2*n for n >= 1
-- statement:
--   1. Cocktail party CP(n) adjacency dimension balance: (n - 1) + 1 + n = 2*n for n >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.cp_adj_dim_balance` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L13-L14

theorem FrontierF134.cp_adj_dim_balance (n : Nat) (hn : 1 ≤ n) :
    (n - 1) + 1 + n = 2 * n := by sorry
