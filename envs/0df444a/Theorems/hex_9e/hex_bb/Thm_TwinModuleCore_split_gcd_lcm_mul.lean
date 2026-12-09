-- Prove2me | Theorems.hex_9e.hex_bb.Thm_TwinModuleCore_split_gcd_lcm_mul
-- name    : TwinModuleCore.split_gcd_lcm_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:17.728269+00:00
-- url     : https://prove2.me/theorems/9ebb7d0c-8b35-5209-9277-3d7630825504
-- title:
--   Split gcd lcm mul: 10. Product-gcd identity for split lcm: gcd(a, a+b) * lcm(a, a+b) = a * (a+b)
-- statement:
--   10. Product-gcd identity for split lcm: gcd(a, a+b) * lcm(a, a+b) = a * (a+b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_gcd_lcm_mul` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L60-L63

theorem TwinModuleCore.split_gcd_lcm_mul (a b : Nat) :
    Nat.gcd a (a + b) * Nat.lcm a (a + b) = a * (a + b) := by sorry
