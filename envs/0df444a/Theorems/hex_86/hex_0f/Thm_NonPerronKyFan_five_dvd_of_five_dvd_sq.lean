-- Prove2me | Theorems.hex_86.hex_0f.Thm_NonPerronKyFan_five_dvd_of_five_dvd_sq
-- name    : NonPerronKyFan.five_dvd_of_five_dvd_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:33:59.901456+00:00
-- url     : https://prove2.me/theorems/860fd26b-0ae3-5bf0-aee8-f936120edbeb
-- title:
--   Five dvd of five dvd sq: ! ### 2. Galois Irrationality of sqrt(5) over Z (Certifying k = 4 Uniqueness & k = 3 Strictness)
-- statement:
--   ! ### 2. Galois Irrationality of sqrt(5) over Z (Certifying k = 4 Uniqueness & k = 3 Strictness)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.five_dvd_of_five_dvd_sq` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L142-L152

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.five_dvd_of_five_dvd_sq (n : Nat) (h : 5 ∣ n * n) : 5 ∣ n := by sorry
