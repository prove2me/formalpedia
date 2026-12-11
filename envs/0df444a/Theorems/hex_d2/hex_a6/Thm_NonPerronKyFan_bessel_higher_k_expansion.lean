-- Prove2me | Theorems.hex_d2.hex_a6.Thm_NonPerronKyFan_bessel_higher_k_expansion
-- name    : NonPerronKyFan.bessel_higher_k_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:34:35.213284+00:00
-- url     : https://prove2.me/theorems/d2a65b95-a7f0-556e-9964-5a303960fc7c
-- title:
--   Bessel higher k expansion (ARR-2026-0JMFAFR2MM84NSH4)
-- statement:
--   Formalized theorem `NonPerronKyFan.bessel_higher_k_expansion` from **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L273-L343

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.bessel_higher_k_expansion (k S0 V1 : Int) :
    ∀ (cs fs : List Int), cs.length = fs.length →
      residualSqList k S0 V1 cs fs
        = k * k * (cs.length : Int)
          - 2 * k * S0 * sumList cs
          - 2 * k * k * V1 * sumList fs
          + S0 * S0 * sumSqList cs
          + 2 * k * S0 * V1 * dotList cs fs
          + k * k * V1 * V1 * sumSqList fs := by sorry
