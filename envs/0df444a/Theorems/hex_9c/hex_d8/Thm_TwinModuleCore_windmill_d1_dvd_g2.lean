-- Prove2me | Theorems.hex_9c.hex_d8.Thm_TwinModuleCore_windmill_d1_dvd_g2
-- name    : TwinModuleCore.windmill_d1_dvd_g2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:59.756007+00:00
-- url     : https://prove2.me/theorems/9cd8875a-8e32-5fe3-a10f-1f51dcfd011d
-- title:
--   Windmill d1 dvd g2: 17. Windmill d1 divides g2: gcd(c+m, r-1) | gcd(c+m, c*(r-1))
-- statement:
--   17. Windmill d1 divides g2: gcd(c+m, r-1) | gcd(c+m, c*(r-1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.windmill_d1_dvd_g2` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L118-L123

theorem TwinModuleCore.windmill_d1_dvd_g2 (c r m : Nat) :
    Nat.gcd (c + m) (r - 1) ∣ Nat.gcd (c + m) (c * (r - 1)) := by sorry
