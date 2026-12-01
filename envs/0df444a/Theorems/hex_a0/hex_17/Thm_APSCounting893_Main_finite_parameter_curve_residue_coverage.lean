-- Prove2me | Theorems.hex_a0.hex_17.Thm_APSCounting893_Main_finite_parameter_curve_residue_coverage
-- name    : APSCounting893.Main.finite_parameter_curve_residue_coverage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:57:38.907604+00:00
-- url     : https://prove2.me/theorems/a0170eaa-848e-5221-b41b-b7a4c1258ca2
-- title:
--   Both directions of finite-curve Laurent residue coverage
-- statement:
--   Let $K$ be algebraically closed and let $B$ be an integral $K$-algebra finite and torsion-free over $K[T]$, with compatible coefficient maps. Let $M$ be a field containing $B$ and algebraic over its function field. Fix the specified extended valuation model on the actual field $E=\overline{K((t))}$.
--
--   Both directions of residue coverage hold:
--
--   1. Every field homomorphism $\rho:M\to E$ preserving the parameter map $T\mapsto t$ and the coefficient field sends $B$ into the valuation ring. Its residues define a $K$-point $b_0:B\to K$ with $b_0(T)=0$.
--   2. Every $K$-point $b_0:B\to K$ with $b_0(T)=0$ is realized by an injective homomorphism $\rho:M\hookrightarrow E$ preserving the same parameter and coefficients, with
--   $$
--   \rho(B)\subseteq\mathcal O_E,\qquad
--   \operatorname{res}(\rho(b))=b_0(b)\quad(b\in B).
--   $$
--
--   This is the finite-parameter curve specialization statement used for both residue containment and residue coverage. Coordinates in the larger field $M$ need not be integral. The theorem holds in arbitrary characteristic, without a separability assumption.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 4.4 and Proposition 4.5, printed pp. 17–18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This isolates both directions of specialization over a finite parameter curve, with the larger field allowing poles in input coordinates.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_parameter_curve_residue_coverage
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] :
    (∀ ρ : M →+* AlgebraicLaurentField K,
      (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
        D.ring.subtype.comp D.polynomialMap →
      ∃ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) ∧
    (∀ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 →
      ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
        (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
          D.ring.subtype.comp D.polynomialMap ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) := by sorry
