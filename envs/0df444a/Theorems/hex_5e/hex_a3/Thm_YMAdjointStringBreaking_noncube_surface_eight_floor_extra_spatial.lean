-- Prove2me | Theorems.hex_5e.hex_a3.Thm_YMAdjointStringBreaking_noncube_surface_eight_floor_extra_spatial
-- name    : YMAdjointStringBreaking.noncube_surface_eight_floor_extra_spatial
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:27:19.472763+00:00
-- url     : https://prove2.me/theorems/5ea3b800-e362-5957-876b-8d321d0aa120
-- title:
--   Noncube surface eight floor extra spatial (ARR-2026-5Y6VS2AD8T924BYJ)
-- statement:
--   Formalized theorem `YMAdjointStringBreaking.noncube_surface_eight_floor_extra_spatial` from **Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-5Y6VS2AD8T924BYJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L75-L78

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_surface_eight_floor_extra_spatial (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 8 <= 4 + k := by sorry
