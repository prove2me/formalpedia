-- Prove2me | Theorems.hex_7a.hex_02.Thm_VpVnpSeparationCore_perm3_ne_det3_over_Z
-- name    : VpVnpSeparationCore.perm3_ne_det3_over_Z
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:34:48.088426+00:00
-- url     : https://prove2.me/theorems/7a025a4e-b262-5546-9e68-7f52407a670b
-- title:
--   Perm3 ne det3 over Z: Concrete integer separation witness: perm3(J_3) = 6 != 0 = det3(J_3) over Z (char 0)
-- statement:
--   Concrete integer separation witness: perm3(J_3) = 6 != 0 = det3(J_3) over Z (char 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VpVnpSeparationCore.perm3_ne_det3_over_Z` from `lean/VpVnpSeparationCore.lean` (`ARR-2026-1E5QXZDKD291RAWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean#L134-L138

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem VpVnpSeparationCore.perm3_ne_det3_over_Z :
    let J3 : Mat3 := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
    perm3 J3 = 6 ∧ det3 J3 = 0 ∧ perm3 J3 ≠ det3 J3 := by sorry
