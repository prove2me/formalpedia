-- Prove2me | Theorems.hex_55.hex_57.Thm_UnitaryCayleySNFCore_t09_pq_sum_check
-- name    : UnitaryCayleySNFCore.t09_pq_sum_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:56:30.058323+00:00
-- url     : https://prove2.me/theorems/55573713-382f-5600-8585-0bdb00b00fb7
-- title:
--   T09 pq sum check (ARR-2026-38RQVSZAGR96JTY4)
-- statement:
--   Formalized theorem `UnitaryCayleySNFCore.t09_pq_sum_check` from **Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse** (`ARR-2026-38RQVSZAGR96JTY4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnitaryCayleySNFCore.lean` (`ARR-2026-38RQVSZAGR96JTY4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Unitary Cayley Graphs Cay(Z_n, Z_n^x): Prime-Power Reduction, Crown Torsion, and Characteristic-3 Distance Collapse", AIRR.SCIENCE record ARR-2026-38RQVSZAGR96JTY4, https://airr.science/papers/ARR-2026-38RQVSZAGR96JTY4/ â€” src/lean/UnitaryCayleySNFCore.lean#L30-L42

theorem UnitaryCayleySNFCore.t09_pq_sum_check (p q : Nat) (hp : p >= 3) (hq : q >= 5) :
    (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 = p * q := by sorry
