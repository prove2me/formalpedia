-- Prove2me | Theorems.hex_5a.hex_a3.Thm_MimoFirCalibration_qPolyEq_of_aux
-- name    : MimoFirCalibration.qPolyEq_of_aux
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:55:48.756351+00:00
-- url     : https://prove2.me/theorems/5aa3d58f-076e-5592-93a2-7104de540dcb
-- title:
--   Q Poly Eq of aux (ARR-2026-26MRFNJPNM82XVWG)
-- statement:
--   Formalized theorem `MimoFirCalibration.qPolyEq_of_aux` from **Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters** (`ARR-2026-26MRFNJPNM82XVWG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MimoFirCalibration.lean` (`ARR-2026-26MRFNJPNM82XVWG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters", AIRR.SCIENCE record ARR-2026-26MRFNJPNM82XVWG, https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/ — lean/MimoFirCalibration.lean#L468-L476

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem MimoFirCalibration.qPolyEq_of_aux {p q : QPoly} : ∀ (n : Nat),
    qPolyEqbAux p q n = true → ∀ k < n, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k) := by sorry
