-- Prove2me | Theorems.hex_53.hex_64.Thm_NonPerronKyFan_sqrt5_irrational_nat
-- name    : NonPerronKyFan.sqrt5_irrational_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:34:49.387906+00:00
-- url     : https://prove2.me/theorems/53640e19-94c6-5bb3-a364-40360c936667
-- title:
--   Sqrt5 irrational nat (ARR-2026-0JMFAFR2MM84NSH4)
-- statement:
--   Formalized theorem `NonPerronKyFan.sqrt5_irrational_nat` from **Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation** (`ARR-2026-0JMFAFR2MM84NSH4`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L154-L186

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.sqrt5_irrational_nat : ∀ a b : Nat, a * a = 5 * (b * b) → a = 0 ∧ b = 0 := by sorry
