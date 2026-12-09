-- Prove2me | Theorems.hex_c3.hex_96.Thm_MatrixFormsSNFCore_t16_det_s_minus_eigen
-- name    : MatrixFormsSNFCore.t16_det_s_minus_eigen
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:24:32.372697+00:00
-- url     : https://prove2.me/theorems/c3967560-954f-5281-bc36-924e438a3fc1
-- title:
--   T16 det s minus eigen (ARR-2026-6TBM5GV6589SD89A)
-- statement:
--   Formalized theorem `MatrixFormsSNFCore.t16_det_s_minus_eigen` from **Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra** (`ARR-2026-6TBM5GV6589SD89A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatrixFormsSNFCore.lean` (`ARR-2026-6TBM5GV6589SD89A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra", AIRR.SCIENCE record ARR-2026-6TBM5GV6589SD89A, https://airr.science/papers/ARR-2026-6TBM5GV6589SD89A/ â€” src/lean/MatrixFormsSNFCore.lean#L62-L64

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem MatrixFormsSNFCore.t16_det_s_minus_eigen (q : Nat) (hq : q >= 2) :
    (q - 1) >= 1 ∧ q * q >= 4 := by sorry
