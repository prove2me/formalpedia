-- Prove2me | Theorems.hex_55.hex_38.Thm_MatrixFormsSNFCore_t09_bil2_eigen_identity
-- name    : MatrixFormsSNFCore.t09_bil2_eigen_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:23:35.902646+00:00
-- url     : https://prove2.me/theorems/553801c9-8027-5c8c-baff-db5c29a2d373
-- title:
--   T09 bil2 eigen identity (ARR-2026-6TBM5GV6589SD89A)
-- statement:
--   Formalized theorem `MatrixFormsSNFCore.t09_bil2_eigen_identity` from **Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra** (`ARR-2026-6TBM5GV6589SD89A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MatrixFormsSNFCore.lean` (`ARR-2026-6TBM5GV6589SD89A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Finite-Field Matrix-Forms Graphs: Coprime Bilinear Distance Laws and Hermitian, Alternating, and Symmetric Spectra", AIRR.SCIENCE record ARR-2026-6TBM5GV6589SD89A, https://airr.science/papers/ARR-2026-6TBM5GV6589SD89A/ â€” src/lean/MatrixFormsSNFCore.lean#L26-L40

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem MatrixFormsSNFCore.t09_bil2_eigen_identity (x : Nat) (hx : x >= 4) :
    x * x - 1 - 3 * (x - 1) = (x - 1) * (x - 2) := by sorry
