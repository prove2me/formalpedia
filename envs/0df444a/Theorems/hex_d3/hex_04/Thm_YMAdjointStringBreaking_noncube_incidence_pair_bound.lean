-- Prove2me | Theorems.hex_d3.hex_04.Thm_YMAdjointStringBreaking_noncube_incidence_pair_bound
-- name    : YMAdjointStringBreaking.noncube_incidence_pair_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:26:28.132496+00:00
-- url     : https://prove2.me/theorems/d3047084-3362-5d5b-a774-9408a0a0ca3d
-- title:
--   Noncube incidence pair bound: Branch (d1): single-slab 4-plaquette tube on p_0 with k >= 1 extra spatial
-- statement:
--   Branch (d1): single-slab 4-plaquette tube on p_0 with k >= 1 extra spatial
--       plaquettes obeys pair-incidence 3k <= k(k-1) => k >= 4, so 4 + k >= 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.noncube_incidence_pair_bound` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L64-L73

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.noncube_incidence_pair_bound (k : Nat) (hk : 1 <= k)
    (hpair : 3 * k <= k * (k - 1)) : 4 <= k := by sorry
