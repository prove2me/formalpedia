-- Prove2me | Theorems.hex_af.hex_3b.Thm_APSCounting893_Main_derivative_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.derivative_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:59:19.693133+00:00
-- url     : https://prove2.me/theorems/af3b6f6c-13be-5fdd-a861-8f2dc29e5119
-- title:
--   Uniform access to actual partial-derivative coefficients retaining the oracle
-- statement:
--   Let $F$ be a natural-number oracle with bit language in counting level $j$, a uniform exponential representation-height bound, and positive rational-node denominators. Let the nonnegative integer $q(x)$ and source-node address $s(x)$ be computed by uniform polynomial-time machines on binary inputs.
--
--   There is one oracle $G$, with positive denominators and a uniform exponential height bound, such that
--   $$\operatorname{Bits}(G)\in C_{j+4443}P,\qquad G(1^3x)=F(x).$$
--   For any actual rational multivariate polynomial $p$, coordinate $i$ and exponent vector $e$, if
--   $$q(x)=e_i+1,\qquad \operatorname{value}_F(s(x))=[X^{e+\mathbf1_i}]p,$$
--   then the designated output node represents exactly
--   $$[X^e]\frac{\partial p}{\partial X_i}.$$
--
--   This gives the uniform coefficient-weighting step used in the source's Jacobian computation. The binary integer multiplier may be exponentially large; its repeated-sum formula has fixed depth, and its bit language is handled by the proved finite-machine simulation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), especially the computation of partial derivatives as coefficient combinations weighted by their exponents, and Lemma 6.1, printed pp. 42–43 (PDF pp. 44–45), https://arxiv.org/pdf/2602.17904. The explicit counting-level increase and retained oracle are formal implementation details. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.derivative_coefficient_access_with_retained_oracle
    (F : Word → ℕ) (N : Word → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ (x : Word) {σ : Type} (p : MvPolynomial σ ℚ) (i : σ) (e : σ →₀ ℕ),
        N x=e i+1 →
        rationalNodeValue F (source x)=p.coeff (e+Finsupp.single i 1) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=(MvPolynomial.pderiv i p).coeff e := by sorry
