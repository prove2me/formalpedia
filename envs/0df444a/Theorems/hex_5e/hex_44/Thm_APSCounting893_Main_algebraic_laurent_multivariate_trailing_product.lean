-- Prove2me | Theorems.hex_5e.hex_44.Thm_APSCounting893_Main_algebraic_laurent_multivariate_trailing_product
-- name    : APSCounting893.Main.algebraic_laurent_multivariate_trailing_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:18:04.888027+00:00
-- url     : https://prove2.me/theorems/5e4496b4-e18e-560b-b29e-063ab0e4bf6e
-- title:
--   Trailing coefficient of an integral multivariate Laurent product
-- statement:
--   Let $K$ be algebraically closed. There is a specified extended $t$-adic valuation and residue model on the actual field $E=\overline{K((t))}$ with the following uniform property.
--
--   Let $p(t)\in K[\mathbf U][t]$, let $c\in E^\times$, and let $S$ be a finite index set. For each $i\in S$, choose $g_i\in\mathcal O_E[\mathbf U]$ whose coefficientwise residue $\overline{g_i}\in K[\mathbf U]$ is nonzero, and a nonnegative integer $\mu_i$. If the actual parameter evaluation satisfies
--   $$
--   p(t)=c\prod_{i\in S}g_i^{\mu_i}\quad\text{in }E[\mathbf U],
--   $$
--   then there is $a\in K^\times$ such that
--   $$
--   \operatorname{TC}_t p=a\prod_{i\in S}\overline{g_i}^{\mu_i}.
--   $$
--
--   Here $\operatorname{TC}_t p$ is the coefficient of the smallest power of $t$ with nonzero coefficient. The conclusion preserves every multiplicity and permits any finite number of auxiliary variables. It applies in arbitrary characteristic, without requiring finite Puiseux ramification.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 5.2 and the trailing-coefficient product calculation in its proof, printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates extraction of the parameter trailing coefficient from a product of integral polynomial factors with nonzero residue.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_multivariate_trailing_product (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ ι : Type) (p : Polynomial (MvPolynomial σ K))
        (c : AlgebraicLaurentField K), c ≠ 0 →
      ∀ (s : Finset ι) (g : ι → MvPolynomial σ D.ring) (μ : ι → ℕ),
        (∀ i ∈ s, MvPolynomial.map D.residue (g i) ≠ 0) →
        Polynomial.eval₂ (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
          (MvPolynomial.C D.parameter.val) p =
          MvPolynomial.C c * ∏ i ∈ s, (MvPolynomial.map D.ring.subtype (g i)) ^ μ i →
        ∃ a : K, a ≠ 0 ∧ p.trailingCoeff =
          MvPolynomial.C a * ∏ i ∈ s, (MvPolynomial.map D.residue (g i)) ^ μ i := by sorry
