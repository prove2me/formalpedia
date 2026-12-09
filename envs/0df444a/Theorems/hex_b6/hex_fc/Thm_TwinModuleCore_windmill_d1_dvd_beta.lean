-- Prove2me | Theorems.hex_b6.hex_fc.Thm_TwinModuleCore_windmill_d1_dvd_beta
-- name    : TwinModuleCore.windmill_d1_dvd_beta
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:17:05.296385+00:00
-- url     : https://prove2.me/theorems/b6fc481c-1a71-52d7-9e92-8e2686e86d3f
-- title:
--   Windmill d1 dvd beta: 18. Windmill d1 divides beta = c + m
-- statement:
--   18. Windmill d1 divides beta = c + m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.windmill_d1_dvd_beta` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L125-L128

theorem TwinModuleCore.windmill_d1_dvd_beta (c r m : Nat) :
    Nat.gcd (c + m) (r - 1) ∣ (c + m) := by sorry
