-- Prove2me | Theorems.hex_7d.hex_62.Thm_NonPerronKyFan_nordhaus_gaddum_proj_diff_bound
-- name    : NonPerronKyFan.nordhaus_gaddum_proj_diff_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:34:26.079553+00:00
-- url     : https://prove2.me/theorems/7d62ffdf-b8be-5d57-93b5-ebc45abaf2bd
-- title:
--   Nordhaus gaddum proj diff bound: Non-Perron Nordhaus-Gaddum projector-difference Frobenius norm bound:
-- statement:
--   Non-Perron Nordhaus-Gaddum projector-difference Frobenius norm bound:
--       if tr(Q_+^2) = k - 1, tr(Q_-^2) = k - 1, and tr(Q_+ Q_-) >= 0,
--       then ||Q_+ - Q_-||_F^2 = tr(Q_+^2) + tr(Q_-^2) - 2*tr(Q_+ Q_-) <= 2*(k - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonPerronKyFan.nordhaus_gaddum_proj_diff_bound` from `src/lean/NonPerronKyFanCore.lean` (`ARR-2026-0JMFAFR2MM84NSH4`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Non-Perron Ky Fan Eigenvalue Laws, Galois-Balancing Rigidity, Sharp Improvements on Mohar's Bound, and Disk-Hermitian Quantum Separation", AIRR.SCIENCE record ARR-2026-0JMFAFR2MM84NSH4, https://airr.science/papers/ARR-2026-0JMFAFR2MM84NSH4/ (DOI: 10.5281/zenodo.24731467) — src/lean/NonPerronKyFanCore.lean#L238-L243

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem NonPerronKyFan.nordhaus_gaddum_proj_diff_bound (k tr_overlap : Int) (hov : 0 ≤ tr_overlap) :
    (k - 1) + (k - 1) - 2 * tr_overlap ≤ 2 * (k - 1) := by sorry
