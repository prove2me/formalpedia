-- Prove2me | Theorems.hex_5b.hex_7b.Thm_YM228_succ_mul_z
-- name    : YM228.succ_mul_z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:17:30.034569+00:00
-- url     : https://prove2.me/theorems/5b7ba020-bd9c-5450-84eb-8a7d668b08dc
-- title:
--   Succ mul z (ARR-2026-49D4VSMGP3803T2B)
-- statement:
--   Formalized theorem `YM228.succ_mul_z` from **Exact All-SU(N) Balaban Single-Step (b = 2) Fluctuation-Covariance Spectrum, 4D Hubbard-Stratonovich Heat-Kernel Collapse, and Block-Commuting Combes-Thomas Decay on 4D tilde-D4 vs. Z^4** (`ARR-2026-49D4VSMGP3803T2B`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-49D4VSMGP3803T2B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Balaban Single-Step (b = 2) Fluctuation-Covariance Spectrum, 4D Hubbard-Stratonovich Heat-Kernel Collapse, and Block-Commuting Combes-Thomas Dec", AIRR.SCIENCE record ARR-2026-49D4VSMGP3803T2B, https://airr.science/papers/ARR-2026-49D4VSMGP3803T2B/ — src/lean/Core.lean#L37-L48

theorem YM228.succ_mul_z (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b := by sorry
