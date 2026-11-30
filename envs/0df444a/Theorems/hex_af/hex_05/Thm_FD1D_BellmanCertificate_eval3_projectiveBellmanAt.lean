-- Prove2me | Theorems.hex_af.hex_05.Thm_FD1D_BellmanCertificate_eval3_projectiveBellmanAt
-- name    : FD1D.BellmanCertificate.eval3_projectiveBellmanAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:48:06.836104+00:00
-- url     : https://prove2.me/theorems/af05cf55-de4a-4108-b765-90f0b97e582c
-- title:
--   Bellman Certificate: eval3 projective Bellman At
-- statement:
--   The Bellman Certificate construction uses the eval3 projective Bellman At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L474-L480
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L474-L480

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_projectiveBellmanAt
    (den s num v : Poly3) (u₀ v₀ z₀ : ℝ) :
    eval3 (projectiveBellmanAt den s num v) u₀ v₀ z₀ =
      projectiveBellmanRealAt (eval3 den u₀ v₀ z₀)
        (eval3 s u₀ v₀ z₀) (eval3 num u₀ v₀ z₀)
        (eval3 v u₀ v₀ z₀) := by sorry
