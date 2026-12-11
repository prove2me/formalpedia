-- Prove2me | Theorems.hex_bf.hex_2c.Thm_NonPerronKyFan_bessel_higher_k_bound
-- name    : NonPerronKyFan.bessel_higher_k_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:35:12.552655+00:00
-- url     : https://prove2.me/theorems/bf2c5ae7-6823-5265-b38e-268dbe27714f
-- title:
--   Bessel higher k bound (ARR-2026-0JMFAFR2MM84NSH4)
-- statement:
--   Formalized theorem `NonPerronKyFan.bessel_higher_k_bound` from **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L345-L374

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.bessel_higher_k_bound (k : Int) (cs fs : List Int)
    (hlen : cs.length = fs.length)
    (hnorm_c : sumSqList cs = k)
    (horth : dotList cs fs = 0)
    (hnorm_f : sumSqList fs ≤ 1) :
    k * (sumList cs * sumList cs + k * (sumList fs * sumList fs))
      ≤ k * k * (cs.length : Int) := by sorry
