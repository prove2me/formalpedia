-- Prove2me | Theorems.hex_5c.hex_69.Thm_TwinModuleCore_split_gcd_shift
-- name    : TwinModuleCore.split_gcd_shift
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:00.619181+00:00
-- url     : https://prove2.me/theorems/5c697ea1-fded-5cf1-aeca-ec9f45cb2dc1
-- title:
--   Split gcd shift: 7. Fundamental split gcd identity: gcd(a, a + b) = gcd(a, b)
-- statement:
--   7. Fundamental split gcd identity: gcd(a, a + b) = gcd(a, b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_gcd_shift` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L45-L48

theorem TwinModuleCore.split_gcd_shift (a b : Nat) :
    Nat.gcd a (a + b) = Nat.gcd a b := by sorry
