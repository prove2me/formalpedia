-- Prove2me | Theorems.hex_c5.hex_9c.Thm_NonPerronKyFan_sqrt5_irrational_int
-- name    : NonPerronKyFan.sqrt5_irrational_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:35:06.531209+00:00
-- url     : https://prove2.me/theorems/c59c6ee4-2511-5d29-adaf-daf462d76f55
-- title:
--   Sqrt5 irrational int: Constructive proof that sqrt(5) is irrational over Z:
-- statement:
--   Constructive proof that sqrt(5) is irrational over Z:
--       if a^2 = 5 * b^2 for integers a, b, then a = 0 and b = 0.
--       Directly certifies that Z^6 cap E_{-sqrt(5)}(C_6) = {0} (forcing 12 | n at k = 4)
--       and Z^6 cap E_{+sqrt(5)}(D C_6 D) = {0} (forcing strict S_3(G) < (3+sqrt(5))/4 n - 3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.sqrt5_irrational_int` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L188-L199

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.sqrt5_irrational_int (a b : Int) (h : a * a = 5 * (b * b)) : a = 0 ∧ b = 0 := by sorry
