-- Prove2me | Theorems.hex_98.hex_e5.Thm_APSCounting893_Main_algebraic_laurent_extended_valuation_model
-- name    : APSCounting893.Main.algebraic_laurent_extended_valuation_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:16:46.770625+00:00
-- url     : https://prove2.me/theorems/98e5127b-7cc8-598d-9760-da94afe8de7f
-- title:
--   An extended t-adic valuation on the actual algebraic closure of a Laurent-series field
-- statement:
--   Let K be an algebraically closed field of arbitrary characteristic, let $L=K((t))$, and let $\Omega$ be the actual algebraic closure of L. There exist an injective field homomorphism
--   $$
--   \psi:\Omega\longrightarrow K((t^{\mathbb Q}))
--   $$
--   and an additive valuation $v:\Omega\to\mathbb Q\cup\{+\infty\}$ such that psi restricts on L to the usual embedding of integral exponents into rational exponents, and
--   $$
--   v(a)=\operatorname{ord}_t(\psi(a))
--   \quad(a\in\Omega),\qquad
--   v(x)=\operatorname{ord}_t(x)
--   \quad(x\in L).
--   $$
--   In the second identity, the integer Laurent order is included in the rational value group; the order of zero remains positive infinity.
--
--   Thus v is an extended t-adic valuation on the actual field $\Omega$. No characteristic-zero, separability or finite-ramification-denominator assumption is made. The Hahn field is used as a model for constructing the extension, while the valuation domain remains the actual algebraic closure of the Laurent-series field required in the finite-field APS argument.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, second bullet: positive-characteristic witnesses use an algebraic closure of K((t)), an extended t-adic valuation, and residues, allowing inseparable extensions. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The construction realizes that valuation extension through the separately proved characteristic-unrestricted algebraic closedness of the rational-exponent Hahn field.

import Definitions.hex_46.hex_a9.Def_HahnSeries_RamificationBound
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_extended_valuation_model (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ)),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) := by sorry
