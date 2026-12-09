-- Prove2me | Theorems.hex_99.hex_99.Thm_UnitaryCayleySNFCore_t11_2p_rank_split
-- name    : UnitaryCayleySNFCore.t11_2p_rank_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:56:42.290216+00:00
-- url     : https://prove2.me/theorems/999990d0-c993-55a5-8a45-98cc174bcca0
-- title:
--   T11 2p rank split (ARR-2026-38RQVSZAGR96JTY4)
-- statement:
--   Formalized theorem `UnitaryCayleySNFCore.t11_2p_rank_split` from **Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse** (`ARR-2026-38RQVSZAGR96JTY4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnitaryCayleySNFCore.lean` (`ARR-2026-38RQVSZAGR96JTY4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse", AIRR.SCIENCE record ARR-2026-38RQVSZAGR96JTY4, https://airr.science/papers/ARR-2026-38RQVSZAGR96JTY4/ â€” src/lean/UnitaryCayleySNFCore.lean#L47-L48

theorem UnitaryCayleySNFCore.t11_2p_rank_split (p : Nat) (hp : p >= 5) :
    2 + (p - 3) + 2 + (p - 1) = 2 * p := by sorry
