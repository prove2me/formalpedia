-- Prove2me | Theorems.hex_a4.hex_f3.Thm_VpVnpSeparationCore_hamming_eq_zero_of_eq
-- name    : VpVnpSeparationCore.hamming_eq_zero_of_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:34:56.136133+00:00
-- url     : https://prove2.me/theorems/a4f3d7b3-55d5-528b-9454-07bcfb981dff
-- title:
--   Hamming eq zero of eq (ARR-2026-1E5QXZDKD291RAWQ)
-- statement:
--   Formalized theorem `VpVnpSeparationCore.hamming_eq_zero_of_eq` from **Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint** (`ARR-2026-1E5QXZDKD291RAWQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/VpVnpSeparationCore.lean` (`ARR-2026-1E5QXZDKD291RAWQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean#L154-L159

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem VpVnpSeparationCore.hamming_eq_zero_of_eq {d : Nat} (x : Fin d → Bool) : hamming x x = 0 := by sorry
