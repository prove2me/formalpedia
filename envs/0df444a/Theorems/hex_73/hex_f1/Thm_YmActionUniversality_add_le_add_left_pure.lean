-- Prove2me | Theorems.hex_73.hex_f1.Thm_YmActionUniversality_add_le_add_left_pure
-- name    : YmActionUniversality.add_le_add_left_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:45:39.689158+00:00
-- url     : https://prove2.me/theorems/73f18fd5-01f0-50b8-acbc-ae40f41e7e47
-- title:
--   Add le add left pure (ARR-2026-3A2NH636EK9JHSCH)
-- statement:
--   Formalized theorem `YmActionUniversality.add_le_add_left_pure` from **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ActionUniversalityCerts.lean` (`ARR-2026-3A2NH636EK9JHSCH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean#L81-L84

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem YmActionUniversality.add_le_add_left_pure (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by sorry
