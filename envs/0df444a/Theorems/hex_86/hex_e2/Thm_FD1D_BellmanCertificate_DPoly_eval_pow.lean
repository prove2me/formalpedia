-- Prove2me | Theorems.hex_86.hex_e2.Thm_FD1D_BellmanCertificate_DPoly_eval_pow
-- name    : FD1D.BellmanCertificate.DPoly.eval_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:02.098514+00:00
-- url     : https://prove2.me/theorems/86e2579b-6f27-52c0-8631-ef2e68acc0d2
-- title:
--   DPoly: eval pow
-- statement:
--   The DPoly construction uses the eval pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L173-L183
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L173-L183

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_pow [Zero R] [One R] [Add R] [Mul R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (x : S) (p : DPoly R) (n : ℕ) :
    eval f x (pow p n) = eval f x p ^ n := by sorry
