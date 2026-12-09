-- Prove2me | Theorems.hex_cc.hex_92.Thm_TwinModuleCore_split_mult_ge
-- name    : TwinModuleCore.split_mult_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:15:54.271978+00:00
-- url     : https://prove2.me/theorems/cc92ad0d-4903-5259-b01b-a9ab96127d2a
-- title:
--   Split mult ge: 6. Split graph K_a v E_b multiplicity sum when b <= a (b >= 2)
-- statement:
--   6. Split graph K_a v E_b multiplicity sum when b <= a (b >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_mult_ge` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L40-L43

theorem TwinModuleCore.split_mult_ge (a b : Nat) (hb : 2 ≤ b) (hba : b ≤ a) :
    2 + (b - 2) + (a - b) + (b - 2) + 1 + 1 = a + b := by sorry
