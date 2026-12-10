-- Prove2me | Theorems.hex_49.hex_66.Thm_YMAdjointStringBreaking_noncube_surface_eight_floor_shifted_cube
-- name    : YMAdjointStringBreaking.noncube_surface_eight_floor_shifted_cube
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:35.991412+00:00
-- url     : https://prove2.me/theorems/4966a636-2df9-5710-a346-ba04425ac4b8
-- title:
--   Noncube surface eight floor shifted cube: Branch (d2): single-slab 4-plaquette tube on q_0 != p_0 leaves >= 3 uncovered
-- statement:
--   Branch (d2): single-slab 4-plaquette tube on q_0 != p_0 leaves >= 3 uncovered
--       links of p_0 (and p_1), forcing |Y_0'| >= 3, |Y_1'| >= 3, so 4 + y0 + y1 >= 10 >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.noncube_surface_eight_floor_shifted_cube` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L80-L85

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_surface_eight_floor_shifted_cube (y0 y1 : Nat)
    (h0 : 3 <= y0) (h1 : 3 <= y1) : 8 <= 4 + y0 + y1 := by sorry
