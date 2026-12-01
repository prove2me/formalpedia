-- Prove2me | Theorems.hex_94.hex_75.Thm_APSCounting893_Main_finite_curve_prescribed_laurent_branch
-- name    : APSCounting893.Main.finite_curve_prescribed_laurent_branch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T21:38:37.518803+00:00
-- url     : https://prove2.me/theorems/9475a932-9948-56ff-819b-33215a86588b
-- title:
--   Prescribed-parameter Laurent branches through every point of a finite curve
-- statement:
--   Let $K$ be an algebraically closed field of any characteristic, and fix an extension of the $t$-adic valuation and its residue map on the actual field
--   $$
--   E=\overline{K((t))}.
--   $$
--   Let $B$ be a domain that is a finite torsion-free $K[T]$-algebra, compatibly a $K$-algebra. Let $M$ be a field algebraic over $B$ with injective structural map, and let $b_0:B\to K$ be a $K$-point over $T=0$.
--
--   There is an injective ring map $\rho:M\to E$ such that
--   $$
--   \rho|_K=\operatorname{id}_K,\qquad
--   \rho(T)=t,\qquad
--   \rho(B)\subseteq\mathcal O_E,\qquad
--   \operatorname{res}(\rho(b))=b_0(b)\quad(b\in B).
--   $$
--   Here the scalar and parameter identities use the actual canonical embeddings, and every element of $B$ has an explicit representative in the valuation ring with the stated residue.
--
--   This is the prescribed-parameter residue-coverage step for a finite dominant curve above the parameter line. The larger algebraic function field $M$ accommodates input-coordinate poles. No separability or characteristic-zero hypothesis is imposed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.2, Proposition 4.5 and its converse proof, printed pp. 17–18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates the finite-curve residue lifting step with its prescribed parameter and extends it to the algebraic Laurent closure required in positive characteristic.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_curve_prescribed_laurent_branch
    (K:Type) [Field K] [IsAlgClosed K] (D:LaurentValuationData K)
    (B M:Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (point:B →ₐ[K] K) (hPoint:point (algebraMap (Polynomial K) B Polynomial.X)=0) :
    ∃rho:M →+* AlgebraicLaurentField K,Function.Injective rho ∧
      (∀c:K,rho (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X))=D.parameter.val ∧
      ∀b:B,∃w:D.ring,w.val=rho (algebraMap B M b) ∧ D.residue w=point b := by sorry
