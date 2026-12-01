-- Prove2me | Theorems.hex_ad.hex_02.Thm_APSCounting893_Main_algebraic_laurent_coordinate_branch
-- name    : APSCounting893.Main.algebraic_laurent_coordinate_branch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:29:54.740637+00:00
-- url     : https://prove2.me/theorems/ad0298f3-92e9-5227-93be-6b0566686ea3
-- title:
--   Prescribed Laurent branches for integral output-coordinate algebras
-- statement:
--   Let $K$ be algebraically closed of arbitrary characteristic and fix extended valuation and residue data on $E_K=\overline{K((t))}$. Let $M$ be a field algebraic over $K(T)$, compatibly a $K[T]$-algebra. Let $v_1,\ldots,v_m\in M$ be integral over $K[T]$. Suppose a polynomial $\tau$ satisfies $\tau(v)=T$, and let $y\in K^m$ satisfy $\tau(y)=0$ and every polynomial relation satisfied by $v$. There is an injective ring homomorphism $\rho:M\to E_K$ fixing $K$ such that
--   $$
--   \rho(T)=t,\qquad \rho(v_j)\in\mathcal O_{E_K},\qquad
--   \operatorname{res}(\rho(v_j))=y_j\quad(1\le j\le m).
--   $$
--   This is the coordinate-algebra form of the converse residue coverage in Proposition 4.5. The larger field may contain input-coordinate poles; separability and finite Puiseux ramification are not required.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Proposition 4.5, converse proof, printed p. 18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the finite integral output-coordinate algebra and prescribed-parameter lifting step.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial
open scoped RatFunc

theorem APSCounting893.Main.algebraic_laurent_coordinate_branch
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (E : Type) [Field E] [Algebra K E]
    [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [Algebra.IsAlgebraic (RatFunc K) E]
    [Algebra (Polynomial K) E] [IsScalarTower K (Polynomial K) E]
    [IsScalarTower (Polynomial K) (RatFunc K) E]
    {m : ℕ} (v : Fin m → E) (y : Affine K m)
    (tau : Polynomials K m)
    (hTau : MvPolynomial.aeval v tau =
      algebraMap (RatFunc K) E (algebraMap (Polynomial K) (RatFunc K) Polynomial.X))
    (hyTau : eval y tau = 0)
    (hv : ∀ j, IsIntegral (Polynomial K) (v j))
    (hker : RingHom.ker (MvPolynomial.aeval v).toRingHom ≤ RingHom.ker (MvPolynomial.eval y)) :
    ∃ rho : E →+* AlgebraicLaurentField K, Function.Injective rho ∧
      (∀ c : K, rho (algebraMap K E c) = LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap (RatFunc K) E
        (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)) = D.parameter.val ∧
      ∀ j, ∃ w : D.ring, w.val = rho (v j) ∧ D.residue w = y j := by sorry
