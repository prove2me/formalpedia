-- Prove2me | Theorems.hex_c1.hex_05.Thm_YangMillsZeroFree_cubes_per_link_counts
-- name    : YangMillsZeroFree.cubes_per_link_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:58:02.262175+00:00
-- url     : https://prove2.me/theorems/c1051f72-934f-560d-8e75-b1db4c3d2141
-- title:
--   Cubes per link counts (ARR-2026-6B99M5B5GM89WV1B)
-- statement:
--   Formalized theorem `YangMillsZeroFree.cubes_per_link_counts` from **One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-6B99M5B5GM89WV1B`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ZeroFreeCerts.lean` (`ARR-2026-6B99M5B5GM89WV1B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean#L147-L152

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem YangMillsZeroFree.cubes_per_link_counts :
    4 * natChoose 2 2 = 4 ∧
    4 * natChoose 3 2 = 12 ∧
    4 * natChoose 4 2 = 24 ∧
    4 * natChoose 5 2 = 40 := by sorry
