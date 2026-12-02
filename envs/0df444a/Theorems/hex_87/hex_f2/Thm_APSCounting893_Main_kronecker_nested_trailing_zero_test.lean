-- Prove2me | Theorems.hex_87.hex_f2.Thm_APSCounting893_Main_kronecker_nested_trailing_zero_test
-- name    : APSCounting893.Main.kronecker_nested_trailing_zero_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:21:37.929249+00:00
-- url     : https://prove2.me/theorems/87f22e99-2434-59ae-a229-53a13c9cf0db
-- title:
--   Kronecker specialization preserves the zero answer of the nested trailing-coefficient test
-- statement:
--   Let $K$ be an infinite field, and let $R(\Theta,x_1,\ldots,x_k,T)$ be nonzero of total degree at most $D$. Choose $B>D$ and substitute $\Theta_i=u^{B^i}$, retaining $x_1,\ldots,x_k,T$; write $\chi$ for this substitution. Then
--   $$
--   \left.(\mathrm{TC}_{x_k}\cdots\mathrm{TC}_{x_1}\chi R)\right|_{x_1=\cdots=x_k=T=0}=0
--   \iff
--   \left.(\mathrm{TC}_{x_k}\cdots\mathrm{TC}_{x_1}R)\right|_{x_1=\cdots=x_k=T=0}=0.
--   $$
--   The left zero is in $K[u]$; the right zero is in the parameter polynomial ring $K[\Theta]$. These are identities of polynomials, rather than a test at one numerical parameter value. There is no characteristic restriction.
--
--   This gives a deterministic formal-parameter version of the stability and trailing-coefficient zero test used in the source algorithm.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.2 (printed pp. 24–25), the trailing-coefficient test in Lemma 6.5 and Theorem 1.3 proof (printed pp. 25–26), and Remark 6.7 (printed p. 27). The Kronecker substitution is a derived deterministic specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.kronecker_nested_trailing_zero_test
    (K : Type) [Field K] [Infinite K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    let chi : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc)) (chi R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by sorry
