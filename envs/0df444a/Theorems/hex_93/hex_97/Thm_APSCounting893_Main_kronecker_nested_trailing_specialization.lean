-- Prove2me | Theorems.hex_93.hex_97.Thm_APSCounting893_Main_kronecker_nested_trailing_specialization
-- name    : APSCounting893.Main.kronecker_nested_trailing_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:59:24.696413+00:00
-- url     : https://prove2.me/theorems/9397bff1-6e7b-5817-b523-5f6e18439f0f
-- title:
--   Deterministic Kronecker specialization preserves nested trailing coefficients
-- statement:
--   Let $K$ be an infinite field, and let $R$ be a nonzero polynomial in $s$ parameter variables and $k+1$ retained variables, of total degree at most $D$. Choose an integer $B>D$, introduce a formal variable $u$, and specialize the parameters by
--   $$
--   \theta_i=u^{B^i}\qquad(0\le i<s).
--   $$
--   Write $\chi$ for this coefficient substitution, retaining the other variables. Then
--   $$
--   \chi\bigl(\mathrm{TC}_{x_{k-1}}\cdots\mathrm{TC}_{x_0}R\bigr)
--   =\mathrm{TC}_{x_{k-1}}\cdots\mathrm{TC}_{x_0}\chi(R),
--   $$
--   with the same successive extraction order on both sides. No characteristic restriction is imposed. The identity takes place over $K[u]$.
--
--   This deterministic specialization is a consequence of the source's bounded nonvanishing conditions for nested trailing coefficients. It replaces independent numerical parameter values by a single formal Kronecker parameter.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.2 (stability of nested trailing coefficients), printed pp. 24–25; arbitrary-characteristic extension in Remark 6.7, printed p. 27. The deterministic Kronecker substitution is a derived specialization of those conditions. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.kronecker_nested_trailing_specialization
    (K : Type) [Field K] [Infinite K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    let chi : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
    chi (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=
      nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc)) (chi R) := by sorry
