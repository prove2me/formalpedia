-- Prove2me | Theorems.hex_5a.hex_f6.Thm_NDLSpread_spread_centering_parallelogram_identity
-- name    : NDLSpread.spread_centering_parallelogram_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:13:31.750179+00:00
-- url     : https://prove2.me/theorems/5af6225c-68b7-5ff7-ba54-820f6d631985
-- title:
--   Spread centering parallelogram identity: Theorem 1 (Parallelogram Identity for Spectral Spread and Centering):
-- statement:
--   Theorem 1 (Parallelogram Identity for Spectral Spread and Centering):
--   For any two real/integer-scaled eigenvalues `d2, dn` with scale `M`:
--     `2 * ((d2 - M)^2 + (dn - M)^2) = (dn - d2)^2 + (dn + d2 - 2 * M)^2`.
--   This exact identity splits the two-eigenvalue quadratic mass into the squared spread
--   plus the squared centering deficit around `1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NDLSpread.spread_centering_parallelogram_identity` from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L26-L70

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.spread_centering_parallelogram_identity (d2 dn M : Int) :
    2 * ((d2 - M) * (d2 - M) + (dn - M) * (dn - M)) =
      (dn - d2) * (dn - d2) + (dn + d2 - 2 * M) * (dn + d2 - 2 * M) := by sorry
