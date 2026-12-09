-- Prove2me | Theorems.hex_ab.hex_fc.Thm_TwinModuleCore_twin_single_dim
-- name    : TwinModuleCore.twin_single_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:15:25.189284+00:00
-- url     : https://prove2.me/theorems/abfc319c-9e0a-53cf-80d8-c387f2532c63
-- title:
--   Twin single dim: 1. Single twin-module contraction dimension balance: (m - 2) + 2 + r = m + r
-- statement:
--   1. Single twin-module contraction dimension balance: (m - 2) + 2 + r = m + r.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.twin_single_dim` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L15-L18

theorem TwinModuleCore.twin_single_dim (m r : Nat) (hm : 2 ≤ m) :
    (m - 2) + 2 + r = m + r := by sorry
