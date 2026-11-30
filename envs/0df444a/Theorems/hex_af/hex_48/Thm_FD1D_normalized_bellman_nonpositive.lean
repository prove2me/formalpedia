-- Prove2me | Theorems.hex_af.hex_48.Thm_FD1D_normalized_bellman_nonpositive
-- name    : FD1D.normalized_bellman_nonpositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:02:33.006614+00:00
-- url     : https://prove2.me/theorems/af4835cc-2cb8-4a50-aad8-f55a8f1095a5
-- title:
--   FD1 D: normalized bellman nonpositive
-- statement:
--   The parent Bellman value is nonpositive throughout the normalized domain.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L407-L424
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L407-L424

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.normalized_bellman_nonpositive
    {h s r : ℝ}
    (hh : 0 ≤ h) (hs : 0 ≤ s)
    (hrLower : -s < r) (hrUpper : r ≤ 1 / 2) :
    B h (h * r) ((s + r) / (s + 1)) ≤ 0 := by sorry
