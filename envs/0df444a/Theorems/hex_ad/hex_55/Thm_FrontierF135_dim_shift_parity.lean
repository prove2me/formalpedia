-- Prove2me | Theorems.hex_ad.hex_55.Thm_FrontierF135_dim_shift_parity
-- name    : FrontierF135.dim_shift_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:26:13.504904+00:00
-- url     : https://prove2.me/theorems/ad55cf30-8788-5fec-a5c4-e79451609dbb
-- title:
--   Dim shift parity
-- statement:
--   5. Scalar parity identity supporting even/odd hypercube dimension matching: flipping parity at index (d - 1) preserves even/odd mod-2 class.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.dim_shift_parity` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L56-L58

theorem FrontierF135.dim_shift_parity (d : Nat) :
    (d % 2 = 0 → (d - 1 + 1) % 2 = 0 ∨ d = 0) ∧ (d % 2 = 1 → (d - 1 + 1) % 2 = 1) := by sorry
