-- Prove2me | Theorems.hex_aa.hex_69.Thm_UnitaryCayleySNFCore_t10_3q_rank_split
-- name    : UnitaryCayleySNFCore.t10_3q_rank_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:56:35.854815+00:00
-- url     : https://prove2.me/theorems/aa692672-ef46-58fd-9eae-ebdb84213f25
-- title:
--   T10 3q rank split (ARR-2026-38RQVSZAGR96JTY4)
-- statement:
--   Formalized theorem `UnitaryCayleySNFCore.t10_3q_rank_split` from **Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse** (`ARR-2026-38RQVSZAGR96JTY4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnitaryCayleySNFCore.lean` (`ARR-2026-38RQVSZAGR96JTY4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse", AIRR.SCIENCE record ARR-2026-38RQVSZAGR96JTY4, https://airr.science/papers/ARR-2026-38RQVSZAGR96JTY4/ â€” src/lean/UnitaryCayleySNFCore.lean#L44-L45

theorem UnitaryCayleySNFCore.t10_3q_rank_split (q : Nat) (hq : q >= 5) :
    (q + 2) + (q - 4) + 3 + (q - 1) = 3 * q := by sorry
