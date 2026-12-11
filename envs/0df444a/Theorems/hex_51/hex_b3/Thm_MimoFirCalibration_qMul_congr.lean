-- Prove2me | Theorems.hex_51.hex_b3.Thm_MimoFirCalibration_qMul_congr
-- name    : MimoFirCalibration.qMul_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:55:03.513759+00:00
-- url     : https://prove2.me/theorems/51b31f0d-f662-5937-9179-56935beb9f47
-- title:
--   Q Mul congr (ARR-2026-26MRFNJPNM82XVWG)
-- statement:
--   Formalized theorem `MimoFirCalibration.qMul_congr` from **Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters** (`ARR-2026-26MRFNJPNM82XVWG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MimoFirCalibration.lean` (`ARR-2026-26MRFNJPNM82XVWG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters", AIRR.SCIENCE record ARR-2026-26MRFNJPNM82XVWG, https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/ — lean/MimoFirCalibration.lean#L125-L134

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem MimoFirCalibration.qMul_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by sorry
