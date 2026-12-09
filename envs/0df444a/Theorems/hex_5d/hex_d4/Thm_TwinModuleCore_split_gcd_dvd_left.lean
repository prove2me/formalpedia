-- Prove2me | Theorems.hex_5d.hex_d4.Thm_TwinModuleCore_split_gcd_dvd_left
-- name    : TwinModuleCore.split_gcd_dvd_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:06.567771+00:00
-- url     : https://prove2.me/theorems/5dd487e9-6a5e-52e3-a354-63dd54933b39
-- title:
--   Split gcd dvd left: 8. Divisibility g | a for g = gcd(a, b)
-- statement:
--   8. Divisibility g | a for g = gcd(a, b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_gcd_dvd_left` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L50-L53

theorem TwinModuleCore.split_gcd_dvd_left (a b : Nat) :
    Nat.gcd a b ∣ a := by sorry
