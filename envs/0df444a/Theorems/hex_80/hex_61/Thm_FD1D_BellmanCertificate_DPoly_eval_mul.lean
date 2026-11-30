-- Prove2me | Theorems.hex_80.hex_61.Thm_FD1D_BellmanCertificate_DPoly_eval_mul
-- name    : FD1D.BellmanCertificate.DPoly.eval_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:33:35.615622+00:00
-- url     : https://prove2.me/theorems/80613541-f5e8-5a0c-bc36-bb51f728ce69
-- title:
--   DPoly: eval mul
-- statement:
--   The DPoly construction uses the eval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L165-L171
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L165-L171

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_mul [Zero R] [Add R] [Mul R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (x : S) (p q : DPoly R) :
    eval f x (mul p q) = eval f x p * eval f x q := by sorry
