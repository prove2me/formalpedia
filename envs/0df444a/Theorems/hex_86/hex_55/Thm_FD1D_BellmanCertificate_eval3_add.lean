-- Prove2me | Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
-- name    : FD1D.BellmanCertificate.eval3_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:02:26.660811+00:00
-- url     : https://prove2.me/theorems/8655cf75-21a9-52a6-ab8e-53fd3494c7aa
-- title:
--   Bellman Certificate: eval3 add
-- statement:
--   The Bellman Certificate construction uses the eval3 add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L275-L280
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L275-L280

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_add (p q : Poly3) (u v z : ℝ) :
    eval3 (p + q) u v z = eval3 p u v z + eval3 q u v z := by sorry
