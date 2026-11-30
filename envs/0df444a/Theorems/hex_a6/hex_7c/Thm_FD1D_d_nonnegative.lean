-- Prove2me | Theorems.hex_a6.hex_7c.Thm_FD1D_d_nonnegative
-- name    : FD1D.d_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:44.578899+00:00
-- url     : https://prove2.me/theorems/a67c2fec-6d94-415d-9edf-17229962f28b
-- title:
--   FD1 D: d nonnegative
-- statement:
--   The FD1 D construction uses the d nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L379-L381
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L379-L381

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.d_nonnegative {y : ℝ} (hy : 0 ≤ y) : 0 ≤ d y := by sorry
