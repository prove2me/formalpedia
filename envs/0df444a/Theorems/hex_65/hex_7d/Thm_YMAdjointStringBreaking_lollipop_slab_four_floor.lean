-- Prove2me | Theorems.hex_65.hex_7d.Thm_YMAdjointStringBreaking_lollipop_slab_four_floor
-- name    : YMAdjointStringBreaking.lollipop_slab_four_floor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:25:39.875144+00:00
-- url     : https://prove2.me/theorems/657d0a5a-9223-59e4-9a19-5a894cf14b84
-- title:
--   Lollipop slab four floor: In bipartite Z^{d-1} (girth 4), a non-empty slab graph H_t with deg(x_0) >= 1
-- statement:
--   In bipartite Z^{d-1} (girth 4), a non-empty slab graph H_t with deg(x_0) >= 1
--       and deg(v) >= 2 for all v != x_0 either has deg(x_0) >= 2 (cycle >= 4 edges)
--       or deg(x_0) = 1 (lollipop: cycle >= 4 edges plus 1 stem edge = 5 >= 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMAdjointStringBreaking.lollipop_slab_four_floor` from `src/lean/StringBreakingCerts.lean` (`ARR-2026-5Y6VS2AD8T924BYJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint String Breaking, Chromomagnetic Gluelump Mass Enclosures, and Zero-N-ality Perimeter-Law Screening in d-Dimensional SU(N) Wilson Lattice Yang-Mill", AIRR.SCIENCE record ARR-2026-5Y6VS2AD8T924BYJ, https://airr.science/papers/ARR-2026-5Y6VS2AD8T924BYJ/ (DOI: 10.5281/zenodo.24647833) — src/lean/StringBreakingCerts.lean#L12-L20

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem YMAdjointStringBreaking.lollipop_slab_four_floor (c_len : Nat) (is_lollipop : Bool)
    (hc : 4 <= c_len) :
    4 <= (if is_lollipop then c_len + 1 else c_len) := by sorry
