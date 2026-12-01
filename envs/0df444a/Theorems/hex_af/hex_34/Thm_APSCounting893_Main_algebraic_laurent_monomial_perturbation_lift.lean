-- Prove2me | Theorems.hex_af.hex_34.Thm_APSCounting893_Main_algebraic_laurent_monomial_perturbation_lift
-- name    : APSCounting893.Main.algebraic_laurent_monomial_perturbation_lift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:10:18.186891+00:00
-- url     : https://prove2.me/theorems/af349ce5-31e0-57f5-abf2-62fd567a674e
-- title:
--   Every finite affine zero lifts through the monomial perturbation
-- statement:
--   Let $K$ be algebraically closed, let $f_1,\ldots,f_n\in K[x_1,\ldots,x_n]$ have a finite common zero set, and let $z$ be any common zero. Choose nonnegative integer exponents $d_1,\ldots,d_n$. Fix the specified extended $t$-adic valuation and residue map on the actual algebraic Laurent field $E=\overline{K((t))}$.
--
--   There is a tuple $q\in E^n$ satisfying
--   $$
--   f_i(q)+tq_i^{d_i}=0\quad(1\le i\le n),\qquad
--   q_i\in\mathcal O_E,\qquad\operatorname{res}(q_i)=z_i.
--   $$
--
--   Thus every point of the finite original affine zero set occurs as the residue of an actual solution of the monomial perturbation. The result works in arbitrary characteristic, without requiring a separable branch or a finite Puiseux denominator.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.5 and Lemma 4.6, printed p. 25 (PDF p. 27), https://arxiv.org/abs/2602.17904: affine finite-zero-set instance of isolated-point coverage under monomial perturbation. Applied in Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 5, Lemma 5.2, printed p. 21, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_monomial_perturbation_lift
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (degrees : Fin n → ℕ)
    (hfinite : {x : Fin n → K | ∀ i, MvPolynomial.eval x (f i) = 0}.Finite)
    (z : Fin n → K) (hz : ∀ i, MvPolynomial.eval z (f i) = 0) :
    ∃ q : Fin n → AlgebraicLaurentField K,
      (∀ j, ∃ w : D.ring, w.val = q j ∧ D.residue w = z j) ∧
      (∀ i, MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) q (f i) +
        D.parameter.val * q i ^ degrees i = 0) := by sorry
