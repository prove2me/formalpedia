-- Prove2me | Theorems.hex_9b.hex_89.Thm_NonPerronKyFan_int_sq_nonneg
-- name    : NonPerronKyFan.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:33:26.314136+00:00
-- url     : https://prove2.me/theorems/9b8971c3-cba5-5fd4-a562-c51450fa511d
-- title:
--   Int sq nonneg (ARR-2026-0JMFAFR2MM84NSH4)
-- statement:
--   Formalized theorem `NonPerronKyFan.int_sq_nonneg` from **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L16-L22

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
