-- Prove2me | Theorems.hex_77.hex_00.Thm_YMAdjointStringBreaking_noncube_surface_eight_floor_wide_slab
-- name    : YMAdjointStringBreaking.noncube_surface_eight_floor_wide_slab
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:19.427064+00:00
-- url     : https://prove2.me/theorems/77001107-365c-5684-a5a3-ddf21b7db554
-- title:
--   Noncube surface eight floor wide slab: Branch (c): single-slab wide tube (|S_0| >= 6): |E_0 \ E(p_0)| >= 2 requires
-- statement:
--   Branch (c): single-slab wide tube (|S_0| >= 6): |E_0 \ E(p_0)| >= 2 requires
--       at least 1 extra spatial plaquette on each slice, giving |S| >= 6 + 1 + 1 = 8
--       (attained sharply by the 1x2x1 domino prism minus {p_0, p_1}).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.noncube_surface_eight_floor_wide_slab` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L57-L62

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_surface_eight_floor_wide_slab (s0 y0 y1 : Nat)
    (hs : 6 <= s0) (h0 : 1 <= y0) (h1 : 1 <= y1) : 8 <= s0 + y0 + y1 := by sorry
