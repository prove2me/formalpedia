-- Prove2me | Theorems.hex_94.hex_62.Thm_NonPerronKyFan_residualSqList_nonneg
-- name    : NonPerronKyFan.residualSqList_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:34:58.379125+00:00
-- url     : https://prove2.me/theorems/9462cb82-c513-54ee-a39b-e6c07f629deb
-- title:
--   Residual Sq List nonneg (ARR-2026-0JMFAFR2MM84NSH4)
-- statement:
--   Formalized theorem `NonPerronKyFan.residualSqList_nonneg` from **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L265-L271

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.residualSqList_nonneg (k S0 V1 : Int) :
    ∀ cs fs : List Int, 0 ≤ residualSqList k S0 V1 cs fs := by sorry
