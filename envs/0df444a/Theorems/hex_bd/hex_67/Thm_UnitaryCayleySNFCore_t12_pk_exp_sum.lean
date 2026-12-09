-- Prove2me | Theorems.hex_bd.hex_67.Thm_UnitaryCayleySNFCore_t12_pk_exp_sum
-- name    : UnitaryCayleySNFCore.t12_pk_exp_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:56:48.170516+00:00
-- url     : https://prove2.me/theorems/bd672c3f-8557-5c4c-94fa-04b5aec46f19
-- title:
--   T12 pk exp sum (ARR-2026-38RQVSZAGR96JTY4)
-- statement:
--   Formalized theorem `UnitaryCayleySNFCore.t12_pk_exp_sum` from **Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse** (`ARR-2026-38RQVSZAGR96JTY4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnitaryCayleySNFCore.lean` (`ARR-2026-38RQVSZAGR96JTY4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse", AIRR.SCIENCE record ARR-2026-38RQVSZAGR96JTY4, https://airr.science/papers/ARR-2026-38RQVSZAGR96JTY4/ â€” src/lean/UnitaryCayleySNFCore.lean#L50-L51

theorem UnitaryCayleySNFCore.t12_pk_exp_sum (n p : Nat) (hn : n >= 2 * p) (hp : p >= 3) :
    (p - 1) + (n - 2 * p + 2) + (p - 2) + 1 = n := by sorry
