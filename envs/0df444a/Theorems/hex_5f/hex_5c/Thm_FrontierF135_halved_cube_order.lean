-- Prove2me | Theorems.hex_5f.hex_5c.Thm_FrontierF135_halved_cube_order
-- name    : FrontierF135.halved_cube_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:25:55.656172+00:00
-- url     : https://prove2.me/theorems/5f5cb6f5-7b8b-54e6-9910-b6d42c7b44ac
-- title:
--   Halved cube order: 1. Halved cube ambient order 2^(d-1) identity for d >= 1: 2 * 2^(d - 1) = 2^d
-- statement:
--   1. Halved cube ambient order 2^(d-1) identity for d >= 1: 2 * 2^(d - 1) = 2^d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.halved_cube_order` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L12-L18

theorem FrontierF135.halved_cube_order (d : Nat) (hd : 1 ≤ d) :
    2 * 2 ^ (d - 1) = 2 ^ d := by sorry
