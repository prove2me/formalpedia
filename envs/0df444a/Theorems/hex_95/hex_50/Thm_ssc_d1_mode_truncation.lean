-- Prove2me | Theorems.hex_95.hex_50.Thm_ssc_d1_mode_truncation
-- name    : ssc_d1_mode_truncation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.160486+00:00
-- url     : https://prove2.me/theorems/9550579d-b211-5c99-a51c-441ce03b81e6
-- title:
--   All mode monomials at or above the precision budget vanish
-- statement:
--   Scale every mode variable $Z$ by $2^{w_Z}$ in a commutative coefficient semiring where $2^p=0$. Evaluating any multivariate polynomial then agrees exactly with summing only the monomials with total weighted exponent less than $p$.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.5, weighted monomials at finite precision. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem ssc_d1_mode_truncation {R σ : Type} [CommSemiring R] (p : ℕ) (modulus : (2:R)^p = 0)
    (P : MvPolynomial σ R) (weight : σ → ℕ) (x : σ → R) :
    MvPolynomial.eval (fun z => (2:R)^(weight z)*x z) P =
      (P.support.filter (fun d => d.sum (fun z k => weight z*k) < p)).sum
        (fun d => P.coeff d * d.prod (fun z k => ((2:R)^(weight z)*x z)^k)) := by sorry
