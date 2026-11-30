-- Prove2me | Theorems.hex_95.hex_94.Thm_APSCounting893_Main_uniform_kronecker_interpolation_coefficient_recovery
-- name    : APSCounting893.Main.uniform_kronecker_interpolation_coefficient_recovery
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:47:48.341014+00:00
-- url     : https://prove2.me/theorems/9594e418-e6a6-4de7-8ebd-f5d064d741e9
-- title:
--   Kronecker coefficient recovery with uniform interpolation weights
-- statement:
--   There is one rational-pair weight oracle $\rho$, with full output bit language in $C_{14403}P$, positive denominators and a common exponential-polynomial bound on numerator and denominator bit lengths, with the following property.
--
--   Let $p\in\mathbb Q[X_0,\ldots,X_{n-1}]$, let $B\ge1$, and assume that every exponent in every monomial of $p$ is less than $B$. For an exponent vector $e$ with all $e_i<B$, put
--   $$\kappa_B(e)=\sum_{i=0}^{n-1}e_iB^i,\qquad D=B^n.$$
--   Then
--   $$[X^e]p=\sum_{a=0}^{D}
--   p\left((a+1)^{B^0},\ldots,(a+1)^{B^{n-1}}\right)
--   \operatorname{value}\rho\left(\langle\langle D,a\rangle,\kappa_B(e)\rangle\right).$$
--   The query notation denotes the explicit framed binary encoding in the formal statement. The oracle depends only on the grid degree, selected node and requested coefficient, and is shared by every polynomial, dimension and radix. The empty-variable and radix-one cases are included.
--
--   This is multivariate coefficient recovery by the source's Kronecker substitution and univariate interpolation. Only the interpolation weights are represented by this oracle; the polynomial evaluations in the displayed identity are the actual evaluations.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.3 and its Kronecker-substitution proof, printed p. 20 (PDF p. 22), together with Lemma 3.2, printed pp. 18–19, https://arxiv.org/pdf/2602.17904. The degree upper bound D=B^n is a harmless larger bound; all monomial digits are strictly below B. Supports the coefficient extraction in Lemma 5.11 and Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_kronecker_interpolation_coefficient_recovery :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ (n B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) ℚ)
        (hSupport : ∀ f ∈ p.support,∀ i,f i < B)
        (e : Fin n →₀ ℕ) (he : ∀ i,e i < B),
        p.coeff e=∑ a : Fin (B^n+1),
          MvPolynomial.eval (fun i : Fin n=>((a.val : ℚ)+1)^(B^i.val)) p*
            (rho (frame (frame (B^n).bits++a.val.bits)++
              (∑ i : Fin n,e i*B^i.val).bits)).value := by sorry
