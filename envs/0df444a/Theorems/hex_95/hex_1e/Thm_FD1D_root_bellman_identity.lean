-- Prove2me | Theorems.hex_95.hex_1e.Thm_FD1D_root_bellman_identity
-- name    : FD1D.root_bellman_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:49.700237+00:00
-- url     : https://prove2.me/theorems/951edc2f-19dd-57b4-883a-cf7fc76a90eb
-- title:
--   FD1 D: root bellman identity
-- statement:
--   Exact polynomial identity behind the root estimate.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L427-L432
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L427-L432

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.root_bellman_identity (h y : ℝ) :
    h ^ 2 / 3 + B h 0 y =
      h ^ 2 * (1 - y) *
        (5 + (1 - y) * (3 + 7 * y + 14 * y ^ 2 + 21 * y ^ 3)) / 24 := by sorry
