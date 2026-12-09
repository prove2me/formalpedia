-- Prove2me | Theorems.hex_97.hex_e2.Thm_TwinModuleCore_twin_local_dim
-- name    : TwinModuleCore.twin_local_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:15:43.073549+00:00
-- url     : https://prove2.me/theorems/97e27ea8-9df4-56b7-b510-64af674347a6
-- title:
--   Twin local dim: 4. Prime-local collapse dimension balance for a single module: (m-1) + (1+r) = m+r
-- statement:
--   4. Prime-local collapse dimension balance for a single module: (m-1) + (1+r) = m+r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.twin_local_dim` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L30-L33

theorem TwinModuleCore.twin_local_dim (m r : Nat) (hm : 1 ≤ m) :
    (m - 1) + (1 + r) = m + r := by sorry
