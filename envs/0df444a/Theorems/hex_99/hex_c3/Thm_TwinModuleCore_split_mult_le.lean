-- Prove2me | Theorems.hex_99.hex_c3.Thm_TwinModuleCore_split_mult_le
-- name    : TwinModuleCore.split_mult_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:15:48.402038+00:00
-- url     : https://prove2.me/theorems/99c3b14b-ac82-548e-ab7e-427f4756a8e8
-- title:
--   Split mult le: 5. Split graph K_a v E_b multiplicity sum when a <= b (a >= 2)
-- statement:
--   5. Split graph K_a v E_b multiplicity sum when a <= b (a >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_mult_le` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L35-L38

theorem TwinModuleCore.split_mult_le (a b : Nat) (ha : 2 ≤ a) (hab : a ≤ b) :
    2 + (a - 2) + (b - a) + (a - 2) + 1 + 1 = a + b := by sorry
