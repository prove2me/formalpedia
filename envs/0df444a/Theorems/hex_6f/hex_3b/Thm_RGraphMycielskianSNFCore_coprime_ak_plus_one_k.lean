-- Prove2me | Theorems.hex_6f.hex_3b.Thm_RGraphMycielskianSNFCore_coprime_ak_plus_one_k
-- name    : RGraphMycielskianSNFCore.coprime_ak_plus_one_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:41:34.466384+00:00
-- url     : https://prove2.me/theorems/6f3b97d5-3a9c-56e1-8005-7000f8a32b6b
-- title:
--   Coprime ak plus one k: 1. Universal coprimality of (a*k + 1) and k for all a, k : Nat
-- statement:
--   1. Universal coprimality of (a*k + 1) and k for all a, k : Nat.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RGraphMycielskianSNFCore.coprime_ak_plus_one_k` from `src/lean/RGraphMycielskianSNFCore.lean` (`ARR-2026-0B7KM8V45E8Y3SHC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cvetkovic's R-Graphs, Generalized (a,k)-Parallel-Subdivision Operators, and Generalized Mycielskians: Local-Global Cut/", AIRR.SCIENCE record ARR-2026-0B7KM8V45E8Y3SHC, https://airr.science/papers/ARR-2026-0B7KM8V45E8Y3SHC/ â€” src/lean/RGraphMycielskianSNFCore.lean#L14-L28

theorem RGraphMycielskianSNFCore.coprime_ak_plus_one_k (a k : Nat) :
    Nat.gcd (a * k + 1) k = 1 := by sorry
