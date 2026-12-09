-- Prove2me | Theorems.hex_db.hex_4a.Thm_TwinModuleCore_windmill_g2_dvd_r_beta
-- name    : TwinModuleCore.windmill_g2_dvd_r_beta
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:17:11.56489+00:00
-- url     : https://prove2.me/theorems/db4a0163-d9f2-5670-adf1-b744208c106c
-- title:
--   Windmill g2 dvd r beta: 19. Windmill divisibility: g2 = gcd(c+m, c*(r-1)) divides r*(c+m) for all c, r, m
-- statement:
--   19. Windmill divisibility: g2 = gcd(c+m, c*(r-1)) divides r*(c+m) for all c, r, m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.windmill_g2_dvd_r_beta` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L130-L133

theorem TwinModuleCore.windmill_g2_dvd_r_beta (c r m : Nat) :
    Nat.gcd (c + m) (c * (r - 1)) ∣ r * (c + m) := by sorry
