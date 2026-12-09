-- Prove2me | Theorems.hex_be.hex_e1.Thm_TwinModuleCore_split_gcd_dvd_sum
-- name    : TwinModuleCore.split_gcd_dvd_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:12.431211+00:00
-- url     : https://prove2.me/theorems/bee1c2b4-a3bf-50e5-a4e5-b86fa31de7bb
-- title:
--   Split gcd dvd sum: 9. Divisibility g | (a + b) for g = gcd(a, b)
-- statement:
--   9. Divisibility g | (a + b) for g = gcd(a, b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_gcd_dvd_sum` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L55-L58

theorem TwinModuleCore.split_gcd_dvd_sum (a b : Nat) :
    Nat.gcd a b ∣ (a + b) := by sorry
