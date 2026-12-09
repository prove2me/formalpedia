-- Prove2me | Theorems.hex_aa.hex_68.Thm_MatrixFormsSNFCore_t15_coprime_mod_q1
-- name    : MatrixFormsSNFCore.t15_coprime_mod_q1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:24:26.825941+00:00
-- url     : https://prove2.me/theorems/aa687c19-28b8-57a1-ac5e-0bd231e916e9
-- title:
--   T15 coprime mod q1 (ARR-2026-6TBM5GV6589SD89A)
-- statement:
--   Formalized theorem `MatrixFormsSNFCore.t15_coprime_mod_q1` from **Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra** (`ARR-2026-6TBM5GV6589SD89A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatrixFormsSNFCore.lean` (`ARR-2026-6TBM5GV6589SD89A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra", AIRR.SCIENCE record ARR-2026-6TBM5GV6589SD89A, https://airr.science/papers/ARR-2026-6TBM5GV6589SD89A/ â€” src/lean/MatrixFormsSNFCore.lean#L57-L60

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem MatrixFormsSNFCore.t15_coprime_mod_q1 (q k : Int) :
    ((q - 1) * k + 1) - k * (q - 1) = 1 := by sorry
