-- Prove2me | Theorems.hex_6a.hex_c9.Thm_RGraphMycielskianSNFCore_mycielskian_bip_mult
-- name    : RGraphMycielskianSNFCore.mycielskian_bip_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:39.318679+00:00
-- url     : https://prove2.me/theorems/6ac9455b-ed78-527f-b08d-559ded8f77ae
-- title:
--   Mycielskian bip mult: 15. Generalized Mycielskian M_r(K_{p,q}) multiplicity sum (p + q >= 2):
-- statement:
--   15. Generalized Mycielskian M_r(K_{p,q}) multiplicity sum (p + q >= 2):
--       2*r + 1 + r*(p + q - 2) = r*(p + q) + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.mycielskian_bip_mult` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L124-L135

theorem RGraphMycielskianSNFCore.mycielskian_bip_mult (p q r : Nat) (hpq : 2 <= p + q) :
    2 * r + 1 + r * (p + q - 2) = r * (p + q) + 1 := by sorry
