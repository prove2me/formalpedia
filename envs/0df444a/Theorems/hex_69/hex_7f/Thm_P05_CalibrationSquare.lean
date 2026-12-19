-- Prove2me | Theorems.hex_69.hex_7f.Thm_P05_CalibrationSquare
-- name    : P05_CalibrationSquare
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T03:47:18.531889+00:00
-- url     : https://prove2.me/theorems/697f8e1b-ea4e-51a3-b2d9-146f0bf1eaa3
-- title:
--   Calibrated two-sample advantage identity
-- statement:
--   For all integers m,p,q, the signed orientation difference p*(m-q)-(m-p)*q equals m*(p-q). Consequently, for every integer tie and challenge parameter c, the oriented acceptance count orientedAccept m p q tie c equals 2*(p*(m-q)*c + (m-p)*q*(m-c)) + tie*m; subtracting its value at c=q from its value at c=p gives 2*m*(p-q)^2.
-- source:
--   P13 workbench A/P05-calibration-square-195300/Proof.lean and README.md; original P05 event P05-20261208T193900Z. Only the integer calibration identity is proved; probability-space independence, runtime, uniform reductions, and PRG existence are not formalized.

import Definitions.hex_e8.hex_57.Def_P05_CalibrationSquareModel

theorem P05_CalibrationSquare : P05CalibrationSquare.Statement := by sorry
