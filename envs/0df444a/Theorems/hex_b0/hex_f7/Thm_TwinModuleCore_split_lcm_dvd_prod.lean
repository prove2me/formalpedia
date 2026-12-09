-- Prove2me | Theorems.hex_b0.hex_f7.Thm_TwinModuleCore_split_lcm_dvd_prod
-- name    : TwinModuleCore.split_lcm_dvd_prod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:35.497185+00:00
-- url     : https://prove2.me/theorems/b0f7a394-41a0-58d0-8c18-1ee0b0afc22b
-- title:
--   Split lcm dvd prod: 13. Divisibility lcm(a, a+b) | a * (a+b)
-- statement:
--   13. Divisibility lcm(a, a+b) | a * (a+b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_lcm_dvd_prod` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L75-L79

theorem TwinModuleCore.split_lcm_dvd_prod (a b : Nat) :
    Nat.lcm a (a + b) ∣ a * (a + b) := by sorry
