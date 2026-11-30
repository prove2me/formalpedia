-- Prove2me | Theorems.hex_be.hex_24.Thm_FD1D_BellmanCertificate_chartOne_check
-- name    : FD1D.BellmanCertificate.chartOne_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:22.546651+00:00
-- url     : https://prove2.me/theorems/be24949c-cdad-56f9-b5f9-9d34f07eee09
-- title:
--   Bellman Certificate: chart One check
-- statement:
--   The Bellman Certificate construction uses the chart One check property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L575-L576
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L575-L576

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem FD1D.BellmanCertificate.chartOne_check : allNonnegative3 chartOne = true := by sorry
