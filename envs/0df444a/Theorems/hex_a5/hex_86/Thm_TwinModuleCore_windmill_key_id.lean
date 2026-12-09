-- Prove2me | Theorems.hex_a5.hex_86.Thm_TwinModuleCore_windmill_key_id
-- name    : TwinModuleCore.windmill_key_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:53.210883+00:00
-- url     : https://prove2.me/theorems/a5868b86-0d22-554e-aa70-5083b4e8b99c
-- title:
--   Windmill key id: 16. Windmill key identity: N + c * (r - 1) = r * (c + m) for r >= 1
-- statement:
--   16. Windmill key identity: N + c * (r - 1) = r * (c + m) for r >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.windmill_key_id` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L103-L116

theorem TwinModuleCore.windmill_key_id (c r m : Nat) (hr : 1 ≤ r) :
    (c + r * m) + c * (r - 1) = r * (c + m) := by sorry
