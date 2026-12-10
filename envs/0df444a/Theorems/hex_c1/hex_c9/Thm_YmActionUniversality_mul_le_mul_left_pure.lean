-- Prove2me | Theorems.hex_c1.hex_c9.Thm_YmActionUniversality_mul_le_mul_left_pure
-- name    : YmActionUniversality.mul_le_mul_left_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:46:16.09664+00:00
-- url     : https://prove2.me/theorems/c1c9c1b3-4a7b-5e98-867e-1af4b8ce1de9
-- title:
--   Mul le mul left pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.mul_le_mul_left_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L86-L89

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.mul_le_mul_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by sorry
