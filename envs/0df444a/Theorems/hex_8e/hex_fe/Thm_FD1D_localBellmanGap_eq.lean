-- Prove2me | Theorems.hex_8e.hex_fe.Thm_FD1D_localBellmanGap_eq
-- name    : FD1D.localBellmanGap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:58:37.161802+00:00
-- url     : https://prove2.me/theorems/8efe1fcc-d447-480f-ba20-ea85321ef252
-- title:
--   FD1 D: local Bellman Gap eq
-- statement:
--   Exact algebra connecting the normalized residual to equation (7).
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L320-L328
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L320-L328

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.localBellmanGap_eq
    {h s r v w : ℝ} (hw : w ^ 2 = normalizedW s v) :
    localBellmanGap h s r v w =
      h ^ 2 * normalizedResidual s r v := by sorry
