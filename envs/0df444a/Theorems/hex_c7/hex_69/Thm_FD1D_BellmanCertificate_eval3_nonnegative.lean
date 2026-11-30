-- Prove2me | Theorems.hex_c7.hex_69.Thm_FD1D_BellmanCertificate_eval3_nonnegative
-- name    : FD1D.BellmanCertificate.eval3_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:33:27.298436+00:00
-- url     : https://prove2.me/theorems/c7695537-2f4e-5271-89d9-aca8ba264ca0
-- title:
--   Bellman Certificate: eval3 nonnegative
-- statement:
--   The Bellman Certificate construction uses the eval3 nonnegative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L557-L564
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L557-L564

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_nonnegative
    {p : Poly3} (hp : allNonnegative3 p = true)
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ eval3 p u v z := by sorry
