-- Prove2me | Theorems.hex_cc.hex_44.Thm_RGraphMycielskianSNFCore_mycielskian_order
-- name    : RGraphMycielskianSNFCore.mycielskian_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:44:17.180156+00:00
-- url     : https://prove2.me/theorems/cc44cf91-e548-5c6b-b5da-5b293d436561
-- title:
--   Mycielskian order: 11. Generalized Mycielskian M_r(G) vertex-order conservation: (r - 1)*n + (n + 1) = r*n + 1
-- statement:
--   11. Generalized Mycielskian M_r(G) vertex-order conservation: (r - 1)*n + (n + 1) = r*n + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.mycielskian_order` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L88-L98

theorem RGraphMycielskianSNFCore.mycielskian_order (n r : Nat) (hr : 1 <= r) :
    (r - 1) * n + (n + 1) = r * n + 1 := by sorry
