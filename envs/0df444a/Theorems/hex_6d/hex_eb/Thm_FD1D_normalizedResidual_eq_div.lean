-- Prove2me | Theorems.hex_6d.hex_eb.Thm_FD1D_normalizedResidual_eq_div
-- name    : FD1D.normalizedResidual_eq_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:01:58.630326+00:00
-- url     : https://prove2.me/theorems/6deb4a78-0969-40ef-ae06-953266a8f318
-- title:
--   FD1 D: normalized Residual eq div
-- statement:
--   The FD1 D construction uses the normalized Residual eq div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L89-L98
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean#L89-L98

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
set_option autoImplicit true
open FD1D
noncomputable section

theorem FD1D.normalizedResidual_eq_div
    {s r v : ℝ}
    (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0)
    (hM : s + 2 + 2 * v ≠ 0) :
    normalizedResidual s r v =
      bellmanPolynomial s r v / bellmanDenominator s v := by sorry
