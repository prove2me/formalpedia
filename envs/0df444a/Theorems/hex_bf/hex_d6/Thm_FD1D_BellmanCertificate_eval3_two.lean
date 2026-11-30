-- Prove2me | Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
-- name    : FD1D.BellmanCertificate.eval3_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:13:03.415192+00:00
-- url     : https://prove2.me/theorems/bfd65021-385c-47c3-b89c-fb6678214bc8
-- title:
--   Bellman Certificate: eval3 two
-- statement:
--   The Bellman Certificate construction uses the eval3 two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L324-L329
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L324-L329

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_two (u v z : ℝ) :
    eval3 (2 : Poly3) u v z = 2 := by sorry
