-- Prove2me | Theorems.hex_53.hex_e6.Thm_APSCounting893_Main_algebraic_laurent_valuation_residue_model
-- name    : APSCounting893.Main.algebraic_laurent_valuation_residue_model
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:20:22.826955+00:00
-- url     : https://prove2.me/theorems/53e68b1e-ce07-5cbd-9feb-54143de3e42d
-- title:
--   Residue specialization for an extended valuation on the actual algebraic Laurent closure
-- statement:
--   Let K be an algebraically closed field of arbitrary characteristic and let $\Omega=\overline{K((t))}$ be the actual algebraic closure of its Laurent-series field. There are an injective Hahn-model embedding psi, an extended additive t-adic valuation v on Omega, and a surjective ring homomorphism
--   $$
--   \rho:\mathcal O_v\longrightarrow K,
--   $$
--   where $\mathcal O_v=\{a\in\Omega:v(a)\ge0\}$, satisfying all of the following.
--
--   The embedding psi extends the usual integer-to-rational exponent inclusion on Laurent series. For every $a\in\Omega$ and $x\in K((t))$,
--   $$
--   v(a)=\operatorname{ord}_t(\psi(a)),\qquad
--   v(x)=\operatorname{ord}_t(x).
--   $$
--   For every $a\in\mathcal O_v$,
--   $$
--   \rho(a)=[t^0]\psi(a),\qquad
--   \rho(a)=0\iff v(a)>0.
--   $$
--   Every coefficient constant $c\in K$ has its actual constant representative in $\mathcal O_v$, and rho sends that representative to c.
--
--   Thus positive valuation is exactly vanishing residue in the actual algebraic Laurent closure, and the residue field is represented by K. No characteristic-zero, separability or common finite-ramification assumption is imposed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, second bullet: extended t-adic valuations and residues on an algebraic closure of K((t)), including inseparable extensions; compare Proposition 4.5, printed p. 18, residue interpretation of limits. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the characteristic-unrestricted valued-field residue interface for that extension.

import Definitions.hex_46.hex_a9.Def_HahnSeries_RamificationBound
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.algebraic_laurent_valuation_residue_model (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ))
      (ρ : (AddValuation.toValuation v).valuationSubring →+* K),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) ∧
      Function.Surjective ρ ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=0 ↔ 0<v x.val) ∧
      (∀ c : K,∃ x : (AddValuation.toValuation v).valuationSubring,
        x.val=algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) (HahnSeries.C c) ∧ ρ x=c) := by sorry
