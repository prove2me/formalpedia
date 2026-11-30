-- Prove2me | Theorems.hex_a1.hex_20.Thm_FD1D_BellmanCertificate_chartEndpoint_check
-- name    : FD1D.BellmanCertificate.chartEndpoint_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:48.889862+00:00
-- url     : https://prove2.me/theorems/a120a2de-1308-44fd-829d-f53c9891b554
-- title:
--   Bellman Certificate: chart Endpoint check
-- statement:
--   The Bellman Certificate construction uses the chart Endpoint check property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L593-L594
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L593-L594

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem FD1D.BellmanCertificate.chartEndpoint_check : allNonnegative3 chartEndpoint = true := by sorry
