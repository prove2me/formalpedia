-- Prove2me | Theorems.hex_86.hex_ff.Thm_APSCounting893_Main_algebraic_laurent_trailing_product
-- name    : APSCounting893.Main.algebraic_laurent_trailing_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:13:44.200908+00:00
-- url     : https://prove2.me/theorems/86ff7a9e-ce26-5b6d-aeed-63672842dd12
-- title:
--   Trailing-product specialization through the actual algebraic Laurent valuation
-- statement:
--   Let K be an algebraically closed field. On the actual algebraic closure E of K((t)), one can choose an extended t-adic valuation and residue map to K with the following property, uniformly for every finite factorization. Let $p(t,T)\in K[t,T]$, let c be a nonzero element of E, and let $z_i$ be finitely many elements of nonnegative valuation, with nonnegative integer multiplicities $M_i$. If the actual substitution of t into E satisfies
--   $$
--   p(t,T)=c\prod_i(T-z_i)^{M_i}\quad\text{in }E[T],
--   $$
--   then for some nonzero a in K,
--   $$
--   \operatorname{TC}_t p
--   =a\prod_i(T-\operatorname{res}(z_i))^{M_i}.
--   $$
--   The chosen valuation model works for all such polynomials and factorizations. No characteristic restriction or bounded Puiseux ramification assumption is imposed. This retains multiplicities when passing the separating factors to the zero fiber in the positive-characteristic APS argument.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, proof of Theorem 5.3 (specialization of the t-series factors) and Remark 6.7 (extended valuation on the algebraic closure of the Laurent-series field), printed pp. 22–23, 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_trailing_product (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (ι : Type) (p : MvPolynomial (Fin 2) K)
        (c : AlgebraicLaurentField K),c≠0 →
      ∀ (s : Finset ι) (z : ι → D.ring) (mu : ι → ℕ),
        MvPolynomial.eval₂Hom
          (Polynomial.C.comp (LaurentValuationData.constantEmbedding K))
          (fun j : Fin 2=>if j=0 then Polynomial.C D.parameter.val else Polynomial.X) p=
          Polynomial.C c * ∏ i∈s,(Polynomial.X-Polynomial.C (z i).val)^mu i →
        ∃ a : K,a≠0 ∧
          MvPolynomial.eval₂Hom Polynomial.C (fun j : Fin 2=>if j=0 then 0 else Polynomial.X)
            (trailingCoefficient 0 p)=
          Polynomial.C a * ∏ i∈s,(Polynomial.X-Polynomial.C (D.residue (z i)))^mu i := by sorry
